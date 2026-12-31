# Lyren依存型カーネル健全性証明ロードマップ

[Lyren](https://github.com/ubugeeei-prod/lyren)の依存型チェッカー（`lyren/compiler/dependent/`、以下kernel）の健全性をLean 4で機械検証するための設計と達成状況をまとめる。

## 1. 到達点と現状

**F1（`ua`・`hcompU`・高階帰納型を除いた範囲）とKubusベースのF2コア（`ua`・Glue・`hcompU`・1D/2D高階帰納型・`Nat`/`Bool`/`Le`/`U32`）について、目標の無矛盾性定理・証明付きチェッカー・Stage 7の`Bool`/`Nat`/`U32` canonicityをすべて証明済みである**（`sorry`なし、`native_decide`なし、標準3公理`propext`/`Classical.choice`/`Quot.sound`のみ）。

さらに、base Kubusを超えるLyren独自の4拡張（離散前層と多項式算術/順序型、CCHM 9.1厳密`Id`と`J`、添字族フォード化と相互再帰グループ、商HITと2D `flat`）のfibrancy（`Model.Fib`）と厳密計算ルールをKubusのcubical setsモデル上で直接証明した。

Lyrenのネイティブ最小エクスポート（`lyren export 1`、`471f6e494e`で本家マージ済み）を直接読む`recheck`により、本家テスト・依存例・`std/proof`の全969ユニットを検証し、**221ユニット（F1: 158件、F2: 63件）を証明付きチェッカーで検証済み（誤拒否0件）**である。本家側へも回帰テスト23件の逆輸入PR（[#7656](https://github.com/ubugeeei-prod/lyren/pull/7656)、マージ済み）、エクスポートのバグ修正PR（[#7675](https://github.com/ubugeeei-prod/lyren/pull/7675)）、非ブロッキングCI PR（[#7679](https://github.com/ubugeeei-prod/lyren/pull/7679)）を出している。

| Stage | 内容 | 状態 |
| --- | --- | --- |
| Stage 0 | 他チェッカーの既知バグ点検 | **完了。** Kubusの既知バグ19件[^1]を点検。該当1件（Glueの`transport`、[#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）はLyren `8449cd2fa9`で修正・クローズ済み |
| Stage 1 | 型ルールのLean定義と対応表 | **完了。** F1ルール集（`LyrenSoundness/F1/`）・F2コア（`KubusCore`+`LyrenSoundness/F2/`）に加え、[rules-correspondence.md](rules-correspondence.md)で`derive_step`/`convertible`/`moved_at`/`composed_at`全分岐を1対1対応付け |
| Stage 2 | エクスポートと独立チェッカー | **完了。** 本家`lyren export 1`（`471f6e494e`）をネイティブ読込する[ExportV1.lean](../recheck/Recheck/ExportV1.lean)を実装。全969ユニットで判定不一致0件・`--claims`フォールバック0件。狙い撃ち攻撃（49分類・3,201件）で発見した`derive_projection`バグ（[#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)）は本家修正済み |
| Stage 3 | F1の無矛盾性と証明付きチェッカー | **完了。** MathlibなしのZF集合モデルでT1（`consistent_le`等）・T2（`checkUnit_sound`）・目標定理（`checker_consistent`）を証明済み |
| Stage 4 | Kubusの監査 | **完了。** モデルビルドと公理検査がCIで通過。信頼境界のステートメントを読解し、`probes/kan/`15件の判定一致を確認 |
| Stage 5 | F2の無矛盾性と証明付きチェッカー | **コア完了・モデル拡張完了。** `LyrenSoundness/F2/`+`audit/Audit/F2Sound.lean`で`1 ≤ 0`・任意の`a > b`・`refuted`・`true ≠ false`の無矛盾性を証明し、`recheck --f2`で63件を検証済み。Lyren独自4拡張の`Model.Fib`意味論を`audit/Audit/F2Model/`で証明済み。`KubusCore`構文へのフォーク配線は保留TODO（[Issue #1](https://github.com/lyren-lang/lyren-soundness/issues/1)） |
| Stage 6 | CIゲート化と台帳整備 | **このrepo側完了・本家PR提出済み。** [ledger.md](ledger.md)・[check-ledger.sh](../tools/check-ledger.sh)・3種の回帰ロックファイル・本家非ブロッキングCI PR（[#7679](https://github.com/ubugeeei-prod/lyren/pull/7679)）を整備 |
| Stage 7 | canonicity・正規化・usage消去 | **一部完了。** `audit/Audit/F2Sound.lean`でF2の`Bool`/`Nat`/`U32` canonicityを証明済み。正規化とusage消去は未着手 |

[^1]: KubusのREADME本文には17件とあるが、`model/README.md`の14件と`docs/metatheory.md`・`docs/inductive-types.md`の5件を合わせると記録数は19件である。全件の点検結果は[experiments/notes.md](../experiments/notes.md#1-stage-0-kubus既知バグ19件の点検結果)に分離した。

## 2. 目標の定理と基本方針

### 2.1 目標の定理

Lyren仕様書`12-kernel.md`の健全性要件を、次の3層に分解する。

| 層 | 主張 | 対象 |
| --- | --- | --- |
| **T1（理論）** | ルールのみから空型`1 ≤ 0`の閉じた項は導出できない | Leanで定義した型ルール |
| **T2（チェッカー）** | チェッカーが受理した宣言にはルールによる導出が存在する | Leanで実装した型チェッカー |
| **T3（対応）** | チェッカーに渡した宣言は`lyr`が受理した宣言と一致する | エクスポートと読み込み |

T1とT2を組み合わせることで目標の定理を得る。

> このリポジトリの証明付きチェッカーが受理したユニットには、`1 ≤ 0`を証明する閉じた項が存在しない。

Lyrenにはプリミティブな空の帰納型がなく、`1 ≤ 0`が空型の役割を担う。`true = false`などの偽の命題は帰納法で`1 ≤ 0`へ帰着できる（[NumbersBridge.lean](../LyrenSoundness/F2/NumbersBridge.lean)で証明済み）。

T3はelaboratorの忠実性に関わるため機械証明の対象外とし、最小エクスポート（`lyren export 1`）、`recheck --claims`による主張の可読表示、および独立チェッカーとの判定照合によって支える。

### 2.2 設計上の4方針

1. **独立した証明支援系（Lean 4）を用いる。** ゲーデルの第二不完全性定理と`12-kernel.md`の「有限のテストや自己ホストの不動点は、これらの主張を保証しない」という原則に従い、Lyren自身には依存しない。
2. **S0実装の直接検証ではなく、エクスポート再検査方式を採る。** kernelはS0で書かれた約4,780行（うち約3,170行をelaboratorと共有）の低水準プログラムであり、そのまま形式化するより、エクスポートされた項と主張をLeanの証明付きチェッカーで調べ直す方が信頼境界を小さく保てる（MetaCoqやLean4Leanと同じアプローチ）。
3. **正規化の証明を待たない。** 燃料付きチェッカーは未停止時に拒否へ倒れる（kernelの`E39`と同じ）ため、健全性（誤受理しないこと）の証明に正規化や決定可能性は不要である。
4. **F1を自前の軽量集合モデルで先に閉じ、F2のCubical部分はKubusを土台にする。** `ua`・Glue・高階帰納型（HIT）を含まないF1にはLyren独自の算術・順序ルールが集中しているため、MathlibなしのZF集合モデルで独立に証明した。Cubical Type Theory（CCHM）の本体は[Kubus](https://github.com/mitschabaude-bot/kubus)（MIT）を土台とする。

### 2.3 スコープ外

- `next`方言の実行時型保存・所有権・リソース・並行性・コード生成の正しさ（別計画の対象）
- Tonoの探索アルゴリズムと証明書生成（kernelを通る証明自体は目標の定理で保護される）
- `usage`（`@ 0`/`@ 1`/`@ q`）・効果行（`u32 / log`）・ペア型のラベル・`opaque`展開制限は受理を減らす向きにしか働かないため、T1では忘却する（usage消去の正しさはStage 7の課題）

## 3. フェーズ構成

```mermaid
flowchart LR
  S0["Stage 0: 既知バグ点検"] --> S1["Stage 1: ルール集・対応表"]
  S0 --> S2["Stage 2: エクスポート・再検査"]
  S1 --> S3["Stage 3: F1無矛盾性・チェッカー"]
  S2 --> S3
  S3 --> S5["Stage 5: F2無矛盾性・チェッカー"]
  S4["Stage 4: Kubus監査"] --> S5
  S5 --> S6["Stage 6: CIゲート化・台帳"]
  S3 -.-> S7["Stage 7: canonicity・正規化・usage"]
```

ここで**F1**は`ua`・`hcompU`・高階帰納型を除いた範囲、**F2**はCubical Type Theory全体を指す。

## 4. 各フェーズの達成状況

### Stage 0: 既知バグ点検（完了）

Kubus開発時に報告された仕様・ルールの誤り19件をLyrenへ当てた。18件は非該当であり、該当した1件（Glueの`transport`で面上の基底型変動を見落とす問題）を[#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)で報告した。Lyren `8449cd2fa9`で「基底型が面上で変化するときは外側の`transport`を中立のまま止める」修正が入り、クローズ済みである。全19件の点検表と調査ログは[experiments/notes.md](../experiments/notes.md#1-stage-0-kubus既知バグ19件の点検結果)にある。

### Stage 1: ルール集と対応表（完了）

F1の全ルールを[LyrenSoundness/F1/Rules.lean](../LyrenSoundness/F1/Rules.lean)、F2コアを`KubusCore/Rules.lean`および[LyrenSoundness/F2/Core.lean](../LyrenSoundness/F2/Core.lean)に定義した。kernelの`derive_step`、`convertible`、`moved_at`、`composed_at`全分岐との1対1対応表（対応ルールまたは範囲外印）は[docs/rules-correspondence.md](rules-correspondence.md)に整理済みである。

### Stage 2: エクスポートと独立チェッカー（完了）

- **ネイティブ最小エクスポート（`lyren export 1`）:** [export-v1-proposal.md](export-v1-proposal.md)および[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)で提案した「項と主張のみ」の形式が、Lyren `471f6e494e`で`lyr check --dependent --export <PATH|->`として本家マージされた。[ExportV1.lean](../recheck/Recheck/ExportV1.lean)でネイティブ読込に対応し、パッチなしで多モジュールユニットを含む全969件を検証できる。
- **独立チェッカー（`recheck/`）:** Lyrenとコードを共有しないLean実装。[recheck/README.md](../recheck/README.md)に仕様と使い方をまとめている。デフォルトモードは未証明、`--f1`は`F1.checkUnit`、`--f2`は`F2.checkUnit`に接続している。
- **バグ検出実績:**
  - 狙い撃ち攻撃（[targeted.py](../recheck/targeted.py)、49分類・3,201件）で`derive_projection`の射影番号`≥ 2`未検査を発見し[#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)で報告（Lyren `3bd4a9cc71`で修正済み）。
  - `lyren export 1`の全件検証で`export.lyr`の`emit_level`が`10^9`以上のレベル定数で生のアリーナ肢番地を出力するバグを発見し、[#7675](https://github.com/ubugeeei-prod/lyren/pull/7675)で修正PRを提出済み。
  - ランダム変異・狙い撃ち攻撃の詳細ログは[experiments/notes.md](../experiments/notes.md#2-stage-2-ランダム変異狙い撃ち攻撃の検証ログ)に分離した。

### Stage 3: F1の無矛盾性と証明付きチェッカー（完了）

Mathlibに依存しないAczel `PSet`/`ZF`集合モデル（[SetModel/](../LyrenSoundness/SetModel)）上に、F1全体（大域定義・`opaque`・パラメータ付き帰納型`data`・多項式正規形`nat`と`recur`・順序型`x ≤ y`と証明無関係性・`bool`・`u32`・厳密`Id`・`PathP`/`transp`/`hcomp`）の健全性（T1: [Sound.lean](../LyrenSoundness/F1/Sound.lean)）と燃料付き双方向チェッカー（T2: [Checker.lean](../LyrenSoundness/F1/Checker.lean)）を証明した。

- **区間の解釈:** 区間変数は`0`/`1`/`どちらでもない`の3値を取りつつ、値は段階によらない単一集合として解釈し、「どちらでもない」を`0`/`1`に置換しても項の値が変わらないことを導出帰納法で示した。
- **順序型と空型:** `x ≤ y`を真なら単元集合`{∅}`、偽なら空集合`∅`と解釈することで、証明無関係性（`leIrr`）と反証（`leRefute`）が直接成り立つ。
- **検証済み定理:** `consistent_le`/`consistent_all`/`consistent_empty`、`checkUnit_sound`、`checker_consistent`、`checker_consistent_ok`。全定理を[Axioms.lean](../LyrenSoundness/Axioms.lean)の`#guard_msgs`で監視している。

### Stage 4: Kubusの監査（完了）

固定リビジョン`3e301e1`（MIT、ルール・チェッカー・メタ理論約2.3万行、モデル約9.6万行）を対象に、[audit/](../audit)でモデル全体をビルドし、`Model.consistent0`・`Model.kernel_consistent0`・`Model.Whnf.canonicity`が標準3公理のみに依存することをCIで確認した。信頼境界の読解記録と`probes/kan/`15件の比較結果は[experiments/notes.md](../experiments/notes.md#3-stage-4-kubus3e301e1監査の読解範囲と所見)にある。

### Stage 5: F2の無矛盾性と証明付きチェッカー（コア・モデル拡張完了）

- **F2コア（完了）:** [LyrenSoundness/F2/Core.lean](../LyrenSoundness/F2/Core.lean)・[NumbersBridge.lean](../LyrenSoundness/F2/NumbersBridge.lean)および[audit/Audit/F2Sound.lean](../audit/Audit/F2Sound.lean)で、`ua`/Glue/`hcompU`・1D/2D HIT・`Nat`/`Bool`/`Le`/`U32`を含むシグネチャについて、`1 ≤ 0`・任意の`a > b`・`Numbers.refuted`・`true = false`の無矛盾性を標準3公理のみで証明した。`recheck --f2`（[F2Bridge.lean](../recheck/Recheck/F2Bridge.lean)）で本家Glue/HITユニット63件を証明付き検証している。
- **F2モデル本体の4拡張（完了）:** base KubusにないLyren独自の4拡張をKubusのcubical setsモデル（`Model.Fib`）上で直接構成・証明した（全18定理に`#guard_msgs in #print axioms`付き、標準3公理のみ）。
  - [Discrete.lean](../audit/Audit/F2Model/Discrete.lean): 離散前層（`fib_discreteC`・`discrete_tube_const`）、多項式正規形`Nat`と`recur`（`natSem_sameNumber_eq`・`natRecSem_recur`）、順序型`x ≤ y`（`fib_leSemC`・`leSem_irr`・`leSem_proves`・`leSem_refuted`・`leSem_10_empty`）
  - [StrictId.lean](../audit/Audit/F2Model/StrictId.lean): Kleene篩表現定理（`sieve_isCof`）、CCHM 9.1厳密`Id`のfibrancy（`fib_idC`）、厳密`J`除去子（`idElimV_mem`・`idElimV_refl`）
  - [IndexedMutual.lean](../audit/Audit/F2Model/IndexedMutual.lean): 厳密`Id`による添字族フォード化（`fib_fordedC`・`fordedCon_mem`・`fordedElim_beta`）と2タグ相互再帰グループ（`fib_mutualLeft`・`fib_mutualRight`）
  - [HigherHIT.lean](../audit/Audit/F2Model/HigherHIT.lean): 商HIT（`fib_quotientC`・`classV_nat`・`relatedPath_mem`・`std/proof/quotient.lyr`のhub-and-spokes `spokePath_mem`・2D `flat`集合切断`flatPath_mem`・厳密除去子`quotientElim_beta`）
- **残課題（保留TODO）:** 上記4拡張を`KubusCore`構文・`Kernel.checkSig`・`Model.Sound`（約1.6万行、canonicity用の`Model.Whnf`約8万行は不要）へフォーク配線し、`ua`/Glueとこれら4拡張を**同一ユニット内で混在させる証明**まで単一のチェッカーで閉じる作業は[Issue #1](https://github.com/lyren-lang/lyren-soundness/issues/1)に保留TODOとして記録した。

### Stage 6: CIゲート化と台帳（このrepo側完了・本家PR提出済み）

- 健全性台帳[docs/ledger.md](ledger.md)と自動整合性チェッカー[tools/check-ledger.sh](../tools/check-ledger.sh)（`sorry`/`admit`/`native_decide`/独自`axiom`の禁止、固定リビジョン一致、全公理ガード存在確認）をCIに組み込んだ。
- 回帰ロックファイル（[accepted.txt](../recheck/accepted.txt)・[f1_verified.txt](../recheck/f1_verified.txt)・[f2_verified.txt](../recheck/f2_verified.txt)）で全969ユニットの退行を日次監視している。
- 本家側へは、回帰プローブ23件の逆輸入PR（[#7656](https://github.com/ubugeeei-prod/lyren/pull/7656)、マージ済み）に続き、`lyren export 1`を使った非ブロッキングCI PR（[#7679](https://github.com/ubugeeei-prod/lyren/pull/7679)）を提出済み。詳細は[docs/lyren-ci-integration.md](lyren-ci-integration.md)を参照。

### Stage 7: canonicity・正規化・usage消去（一部完了）

| 性質 | 内容 | 状態・先行研究 |
| --- | --- | --- |
| canonicity | 閉じた`Bool`/`Nat`/`U32`項が標準形に計算される | **F2で証明済み**（`canonicity_bool`/`canonicity_nat`/`checker_canonicity_u32`）。Huber、Coquand–Huber–Sattler、Kubus |
| 正規化と決定可能性 | `E39`が資源制限であり理論的な未決定性ではないこと | 未着手。Sterling–Angiuli（Cartesian版） |
| usageと消去 | 消去された入力が出力を変えないこと | 未着手。Abel–Danielsson–Eriksson |

## 5. Lyren独自ルールとKubusとの差分

### 5.1 Lyren独自の算術・順序ルール（すべて証明済み）

| ルール（`12-kernel.md`） | 証明した定理 | 場所 |
| --- | --- | --- |
| 積の和の多項式正規形変換 | `normal_value`, `sameNumber_eq` | [Numbers/Forms.lean](../LyrenSoundness/Numbers/Forms.lean) |
| 数え上げによる`x ≤ y`証明 | `atMost_le` | [Numbers/Forms.lean](../LyrenSoundness/Numbers/Forms.lean) |
| 順序証明の和・積・スカラー倍・帰結 | `Proves.sound` | [Numbers/Orders.lean](../LyrenSoundness/Numbers/Orders.lean) |
| 不可能な順序の反証 | `refuted_sound`, `no_proof_of_empty` | [Numbers/Orders.lean](../LyrenSoundness/Numbers/Orders.lean) |
| `nat`帰納法の末尾定数ステップ（`recur`） | `recur_value` | [Numbers/Induction.lean](../LyrenSoundness/Numbers/Induction.lean) |
| 順序の証明無関係性・離散型の定数`hcomp`/`transp` | `F1.Sound`, `Audit.F2Model.Discrete` | [F1/Sound.lean](../LyrenSoundness/F1/Sound.lean), [Discrete.lean](../audit/Audit/F2Model/Discrete.lean) |

### 5.2 LyrenとKubusの差分

| 差分項目 | 扱い |
| --- | --- |
| `refl`で厳密計算する`Id`（CCHM 9.1） | F1で完全証明、F2モデル（`Model.Fib`）を[StrictId.lean](../audit/Audit/F2Model/StrictId.lean)で証明済み |
| 多項式正規形算術・順序型 | F1で完全証明、F2モデルを[Discrete.lean](../audit/Audit/F2Model/Discrete.lean)で証明済み |
| 添字族・相互再帰グループ | F2モデルを[IndexedMutual.lean](../audit/Audit/F2Model/IndexedMutual.lean)で証明済み |
| 商HIT（hub-and-spokes）・2D `flat` | F2モデルを[HigherHIT.lean](../audit/Audit/F2Model/HigherHIT.lean)で証明済み |
| 非有界レベル・レベル多相 | `F1Bridge`/`F2Bridge`で`maxLevel ≤ 4`へ単相化。単一ZF階層を超える一般化は[Issue #1](https://github.com/lyren-lang/lyren-soundness/issues/1)で保留 |
| 関数を通る再帰・族パラメータ付き帰納型 | `recheck`（未証明）で検査済み。`F2Bridge`では`unsupported` |
| KubusにあってLyrenにないもの（宇宙の累積性・pathのeta・面上限定の側面比較） | Lyren側がより厳しいため健全性の障害にはならない |

## 6. 信頼境界（TCB）と残る仮定

証明が完了しても、以下の要素は信頼境界（TCB）として残る。

- **Lean 4のカーネルと標準3公理**（`propext`、`Classical.choice`、`Quot.sound`）
- **ルール集の妥当性:** Leanで定義したルールが意図した型理論を記述していること（[rules-correspondence.md](rules-correspondence.md)で人手照合）
- **T3（elaboratorの忠実性）:** elaboratorがソースを別の主張へ読み替えた場合、読み替え後の主張が検証される（`trusted.md`の「What the kernel cannot see」と同一の限界）
- **実行環境:** Leanコンパイラ・ランタイムおよびハードウェア
- **Tono:** kernelを通過した証明は保護されるが、`lyr check`の2回再生ロジック自体は対象外

## 7. 決定事項と未解決の課題

| 項目 | 結論・状態 |
| --- | --- |
| 証明言語・配置 | Lean 4、Lyren本体外の独立リポジトリ（`lyren-lang/lyren-soundness`） |
| Cubicalの土台 | Kubus（`3e301e1`、MIT） |
| Lyrenの版管理 | 実行確認は常に最新`main`（`.lyren/`を毎回更新）。コード読解時はコミットハッシュを併記 |
| Glueの`transport`ルール（Stage 0） | **確定。** Lyren `8449cd2fa9`（[#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）で修正済み |
| Lyren側エクスポート（Stage 2） | **完了。** `lyren export 1`が`471f6e494e`で本家マージ済み（big-level修正は[#7675](https://github.com/ubugeeei-prod/lyren/pull/7675)） |
| `KubusCore`フォーク配線（Stage 5残差） | **保留TODO（[Issue #1](https://github.com/lyren-lang/lyren-soundness/issues/1)）。** 本家ルール安定・混在証明の増加をトリガーに着手 |
| 本家CIの必須ゲート化（Stage 6） | 非ブロッキングPR（[#7679](https://github.com/ubugeeei-prod/lyren/pull/7679)）提出済み。1〜2週間の安定運用後に必須化を検討 |
| レベル上限・ライセンス表記 | 単一モデル内は`maxLevel = 4`固定。Kubusをフォーク取り込みする時点でMIT表示を付与 |

関連するLyren本家のIssue: #12（独立チェッカー）、#68（cubical kernel）、#4411（kernelの現状）、#6912（Glue `transport`）、#7581（`lyren export 1`）、#7585（`derive_projection`）。

## 8. 出典

| 文献 | 役割 |
| --- | --- |
| Cohen, Coquand, Huber, Mörtberg, [Cubical Type Theory](https://arxiv.org/abs/1611.02108)（CCHM） | Lyrenが従うDe Morgan Cubical Type Theoryと9.1節厳密`Id` |
| Coquand, Huber, Mörtberg, [On Higher Inductive Types in Cubical Type Theory](https://arxiv.org/abs/1802.01170) | `transp`/`hcomp`の分離と高階帰納型 |
| [Kubus](https://github.com/mitschabaude-bot/kubus)（`docs/metatheory.md`, `model/README.md`, `model/PROOF.md`） | F2の土台と既知バグ記録 |
| Orton, Pitts, [Axioms for Modelling Cubical Type Theory in a Topos](https://arxiv.org/abs/1712.04864) | 公理的cubicalモデル構築の参照 |
| Licata, Orton, Pitts, Spitters, [Internal Universes in Models of Homotopy Type Theory](https://arxiv.org/abs/1801.07664) | 宇宙の内部構成 |
| Huber, [Canonicity for Cubical Type Theory](https://arxiv.org/abs/1607.04156) / Coquand, Huber, Sattler, [Canonicity and homotopy canonicity](https://arxiv.org/abs/1902.06572) | canonicity |
| Sterling, Angiuli, [Normalization for Cubical Type Theory](https://arxiv.org/abs/2101.11479) | Cartesian版の正規化 |
| Adjedjほか, [Martin-Löf à la Coq](https://arxiv.org/abs/2310.06376) / Sozeauほか, [MetaCoq](https://github.com/MetaCoq/metacoq) / Carneiro, [Lean4Lean](https://arxiv.org/abs/2403.14064) | エクスポート再検査型・証明付きチェッカーの先例 |
| Abel, Danielsson, Eriksson, [A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized](https://doi.org/10.1145/3607862) | usageと消去 |
