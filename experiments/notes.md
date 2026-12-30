# 検証ログ・補足資料

[ロードマップ](../docs/roadmap.md)の本筋から分離した詳細な点検表・実験ログ・監査記録をまとめる。

## 1. Stage 0: Kubus既知バグ19件の点検結果

Kubusの`model/README.md`（14件: 1〜6、P1〜P7、P9）、`docs/metatheory.md`および`docs/inductive-types.md`（5件: P8、P10、P11、M4、M5）に記録された計19件をLyren（`f993c849b`でコード読解、`296b80d43`〜`8449cd2fa9`で実測）へ当てた結果である。

| Kubusの記録 | 内容 | Lyrenでの判定 |
| --- | --- | --- |
| 1 | `unglue`が同値を持たず別の同値と混ざる（矛盾） | 非該当。レコード87は型と側面をすべて保持（`glue.lyr`の`unglued`） |
| 5 | `unglue (glue ...)`の計算が同値の一致を確認しない（矛盾） | 非該当。要素の型が変換で一致する場合のみ基底を取り出す |
| P1 | 構成子の境界をその構成子自身のルールで検査する（矛盾） | 非該当。検査済みの構成子のみに型を与える（`probes/sums/`の2件が拒否） |
| P2 | 境界で前の構成子に渡す引数の型一致を確認しない | 非該当。端点は通常の型付けで検査され、不一致は`E37`（`end_takes_another_type.lyr`） |
| 6 | Glueの線が面`f`上で一定でも基底型が`f`上で動きうる | **該当。** [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)で報告し、Lyren `8449cd2fa9`で修正・クローズ済み |
| 3 | 型のない`lam`が集合モデルで解釈できない | 非該当。関数レコード（12）は定義域を持つ |
| 4 | levelに上限がないとLean内の単一モデルに収まらない | 理論設計上の制約。単一モデルでは上限固定で扱う |
| 2 | Glue型が型であることから中の型と同値の整形式性を逆推論する | 非該当。Glue型に出会うたびに基底型と各側面の同値を検査（`derive_glued`） |
| P6, P9 | 境界が成り立つ面上で`elim`や`transport`が型の合わない引数を使う | 非該当。各セルの端点を代入してから検査するため端点・側面へ簡約済み |
| P3, P8, P11 | 構成子を削った宣言の上で宣言を検査する | 非該当。宣言中の帰納型はペイロードとしてのみ保持され計算不能（`misplaced`/`misfit_end`） |
| P4, P5, P7, P10 | 引数列を項の形から読む | 非該当。`elim`のメソッド列は構成子数と一致するリンク（53）であることを検査（`verify_methods`） |
| M4 | `unglue`と`glue`要素の同値に対する合同性 | Lyrenは側面の同値も比較（`same_unglued`/`same_element`） |
| M5 | 線全体で成り立つ面と次元代入の交換 | kernelは導出を保持せず代入のたびに再計算する |

### `#6912`（Glueの`transport`）の詳細調査ログ

- `296b80d43`〜`99ecddf3b1`で、`trans flat_one flat_two`が生成するGlueの線（面`j = 0 ∨ j = 1`上で外側のGlue型は`light`で一定だが、基底型`glue {k = 0 -> ..., k = 1 -> ...} light`は`k`で変化）に対し、`moved_glued`が基底型を同じ面`f`のまま`moved`へ渡すことを確認した。
- 面の各セル上で基底型が一定でない場合に`transport`を中立のまま止める18行パッチ（[stay_where_the_inside_moves.patch](../probes/glue/stay_where_the_inside_moves.patch)）を当て、依存テスト・例816件（受理281件、拒否535件）で判定が変わらないことを確認した。
- Lyren `8449cd2fa9`（Refs [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）でこの修正が取り込まれ、[inside_moves_where_the_line_rests.lyr](../probes/glue/inside_moves_where_the_line_rests.lyr)と[end_where_the_line_rests.lyr](../probes/glue/end_where_the_line_rests.lyr)はいずれも`E38`で拒否されるようになった。

## 2. Stage 2: ランダム変異・狙い撃ち攻撃の検証ログ

### ランダム変異（`tools/recheck.sh --mutants 40 --seed 7`、Lyren `afe362c3ef`）

受理済み208ユニットの各レコードを1か所ずつ40通り書き換えた比較結果:

| 件数 | 内訳 |
| --- | --- |
| 4,634 | 双方受理（未参照欄または型保存変換） |
| 2,817 | 双方拒否 |
| 844 | kernelのみ拒否（保存済み呼び出し`32`の再生566件、未到達レコード261件、usage 13件、未分類4件） |
| **0** | **kernel受理・`recheck`拒否** |
| 25 | kernelがtrapまたは限界で停止 |

この過程で`recheck`側のバグ3件（数値マークの読み取り2件、構成子リスト終端の読み取り1件）を発見・修正した。

### 狙い撃ち攻撃（`tools/recheck.sh --targeted`、Lyren `60b33e1075`）

宣言から到達可能なレコードを辿り49ルール分類の攻撃を自動生成する[targeted.py](../recheck/targeted.py)で208ユニットへ計3,201件を実行:

- 双方拒否: 3,122件（うち`--f1`でも1,665件を双方拒否）
- kernelのみ拒否: 18件（全件が保存済み呼び出し`32`由来）
- **kernelのみ受理・`recheck`/`--f1`双方拒否: 1件**（`proj_oob_index`: `pair_group_as_inputs_twin.lyr`の射影番号を`2`へ改変）。`kernel.lyr`の`derive_projection`に`second b term < 2`検査が欠落していたためで、[#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)で報告しLyren `3bd4a9cc71`で修正・クローズされた。

### `--claims`表示の検証（Lyren `60b33e1075`）

全212受理ユニット（1,823宣言）で`recheck --claims`を検証し、`Show.lean`のバグ2件（2節オーバーロード`tag 29`未対応、`natrec`/`cases`の分岐ペア誤走査による`?0`出力）を修正してフォールバック0件とした。

## 3. Stage 4: Kubus（`3e301e1`）監査の読解範囲と所見

`docs/metatheory.md`が信頼境界として挙げる定義・ステートメントをすべて読解した（検査器内部実装・メタ理論・モデル証明本体はLean 4のカーネルによる型検査に委任）。

| ファイル | 読解範囲 |
| --- | --- |
| `KubusCore/Syntax.lean` | 全文（区間・面・項・代入・`comp`/`transpGlueWith`/`hcompU`・帰納型宣言） |
| `KubusCore/Meta/Minimal.lean` | 全文（`Wf0`/`HasTy0`/`EqTm0`/`DataDecl.Wf0`/`WfSig0`/`Consistent0`） |
| `KubusCore/Rules.lean` | 構造ルール・帰納型ルール・末尾定義（`WfSig`/`Consistent`） |
| `KubusCore/Boundary.lean`, `KubusCore/Meta/Defs.lean` | 全文 |
| `model/Model/Minimal.lean`, `model/Model/Canon/Statement.lean` | 全文（無矛盾性・canonicityのステートメント） |
| `KubusCore/Kernel/Main.lean` | `checkSig`の型と`checkSig_sound`のステートメント |

### 主な確認事項

- `Consistent0`は空文脈（変数・次元・面制限なし）において`(A : U₀) → A`の閉じた項が存在しないことを述べており、仮定`WfSig0 S`は空シグネチャおよび自然数・円の宣言で満たされる（空虚ではない）。
- `kernel_consistent0`の仮定は`checkSig S = .ok h`であり、実行時にはLean処理系・ランタイムを信頼する。
- `maxLevel = 4`固定、帰納型引数は非再帰型または同パラメータでの自身のみ（添字なし）、構成子境界は引数と先行構成子のみという制約がLyrenとの差分表と一致する。
- 引数なし帰納型上の`transp`が恒等であること（`transpData0`）はKubusのルール・モデルに既に含まれる。
- Glueの`transp`は`transpGlueWith`により`unglue`側面付き`comp`で計算する（`#6912`の修正案1に相当）。
- `probes/kan/`の15主張（`.lyr`/`.ktt`）をLyrenとKubus双方で照合し、14件双方受理・1件双方拒否で完全一致した。Kubusライブラリの`transport`は`comp`定義のためHIT上で空箱が残るが、Lyrenの`transport`に対応するのはKubusの`transp`である。
