# Lyren 書き出し形式 v1 設計案と相談ドラフト

> **位置づけ:** [ロードマップ](roadmap.md#段階2-書き出しと二つ目の検査器)の段階2で残っている
> 「項と主張だけに絞った書き出し形式を Lyren に提案する」ための設計案と、Lyren 側（ubugeeei さん）に
> 事前に相談するための論点整理です。[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581) で相談を提出済み。

---

## 1. なぜ今の版0（`lyren records 0`）をそのまま提案しないのか

現在の手元パッチ（[recheck/export.patch](../recheck/export.patch)）は、アリーナ上のレコードを
アドレス順にそのままダンプする版0（`lyren records 0`）を出力します。検証の立ち上げには十分でしたが、
Lyren 本体へ提案する形式としては次の問題があります。

1. **読み手・elaborator の内部記録が混ざる** — 宣言の構文ノード（`60`）、名前束縛（`18`）、パス文字列（`21`）、
   引数リスト（`14`）、代入環境（`25`）、ブロック（`27`）、未展開の呼び出し記録（`92`）、保存された呼び出し（`32`）などが
   大量に混在します。たとえば 2 宣言だけの [identity.lyr](../recheck/tests/identity.lyr) でも 80 レコードのうち
   検査器が実際に読むのはごく一部です。
2. **アリーナのメモリ配置に依存する** — `65620 + 20 * k` のようなバイトアドレスや、3 ワード固定長のパッキング
   （`10^9` 基数の分割数値、義務バイト、マークバイトの位置など）がそのまま露出しており、Lyren 側のメモリレイアウト変更で
   即座に壊れます。
3. **「項と主張だけ」の原則を満たさない** — Lyren 自身の
   `tests/soundness/sources/small_kernels.md` と `lean.md#files-and-replay` が他の二つ目の検査器
   （`nanoda`、`lean4lean`、`mm0`）の失敗から導いた 3 原則に照らすと、版0 は 1 つ目を満たしていません。

| `small_kernels.md` の原則 | 版0（`lyren records 0`） | 版1（`lyren export 1`・本案） |
| --- | --- | --- |
| **項と主張だけを書き、導けるものは書かない** | 導出済みの値は書かないが、読み手・環境・キャッシュの記録が混ざる | 宣言から到達可能な項・型・和型・主張のみ。導ける規則（recursor の型、shape、arity 等）は一切書かない |
| **名前は番号でファイル全体を通じて一つの意味に固定する** | アリーナのバイトアドレス（疎・レイアウト依存） | 1 始まりの密な連番 ID（DAG 順・前方参照なし） |
| **知らない行・鍵で失敗し、検査した主張の一覧で終える** | 未知行・順序異常は失敗するが、主張一覧はレコード走査から復元 | 未知命令・引数数・範囲外 ID・末尾行で必ず失敗し、`end` にノード数と宣言数を明記 |

---

## 2. 設計方針（`lyren export 1`）

### 2.1 基本制約

- **行指向の平文 ASCII** — Lyren の S0 実装からヒープ確保や複雑なシリアライザなしで逐次出力でき、
  Lean・Rust 等の独立検査器からも数十行で厳格にパースでき、差分も読めます。
- **1 始まりの密な連番 ID（厳密な DAG 順）** — 各行が `id = 1, 2, ...` を昇順に定義します。
  すべての参照 ID は `< 現在の id` に制限します。これにより **循環参照が構文レベルで不可能** になり、
  共有部分項（DAG 共有）もそのまま保てます。
- **相互再帰和型も前方参照なしで表現する** — Lyren の規則では、和型グループの家族（family）の型は
  グループ内のどの和型も参照できません。構成子の型だけがグループ内の和型を参照できます。
  したがって、`sum` をグループ分すべて並べて ID を割り当ててから `ctor` を並べ、`group` で確定すれば、
  相互再帰和型でも前方参照が不要です。
- **名前（表示用）は意味論から完全に分離する** — ソース上の識別子文字列は `name` 行で任意に付与できるだけで、
  型検査・変換は一切参照しません（`nanoda` #68「名前に依存する高速算術」や #74「補助名との衝突」を構造的に防ぐ）。
- **末尾の完全性** — `end <node_count> <decl_count>` で閉じ、後続行（末尾改行 1 つを除く）を禁止します。
  また検査器は受理した宣言の主張一覧を必ず出力し、静かなスキップ（`lean4lean` / `nanoda` の replay 欠陥）を防ぎます。

### 2.2 版0 と 版1 の対比（`identity.lyr`）

```lyren
let id : ∀ (a : type 0) -> a -> a := | a x -> x
let x  : bool := id bool true
```

版0 では 80 行のアリーナダンプ（`65620..67200`）になりますが、版1 では到達可能な項と主張だけの 17 行になります。

```text
lyren export 1
1 lconst 0
2 univ 1
3 key 0
4 key 0
5 var 3
6 pi 4 5 5
7 pi 3 2 6
8 key 0
9 key 0
10 var 8
11 var 9
12 lam 9 10 11
13 lam 8 2 12
14 def 7 13 id
15 bool
16 true
17 def 15 16 x
end 17 2
```

- 読み手レコード（`21`, `60`, `14`, `27`, `18`, `25`, `92`）も、保存された呼び出し（`32`）も、
  バイトアドレスも一切現れません。
- `14` と `17` の末尾の `id` / `x` は表示専用ヒント（省略可）であり、検査器は数値 ID だけで型検査します。

---

## 3. 構文と全命令一覧（F1 + F2 対応）

1 行は空白区切りのトークン列です。1 行目がヘッダ、最終行が `end`、その間が 1 始まりの連番レコード行です。

```text
file   ::= "lyren export 1\n" node* "end " nat " " nat "\n"
node   ::= id " " op (" " arg)* "\n"       -- id = 1, 2, ..., N（厳密に連続）
```

すべての `ref`（他ノードの ID）は `1 <= ref < id` を満たさなければなりません（省略可能参照のみ `0` を許容）。

### 3.1 束縛鍵・レベル・次元（面）

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `key` | `<flags>` | `1` (`x=0`) | 一意な束縛鍵（`flags`: 下位ビットで任意の補助情報、あるいは常に `0` — 相談項目 Q2） |
| `lconst` | `<n>` | `15` (`x=0`) | 定数宇宙レベル `n`（10 進非負整数、上限分割なし） |
| `lvar` | `<key> <off>` | `15` (`x≠0`) | レベル変数 `key + off` |
| `lmax` | `<l1> <l2>` | `16` | `max(l1, l2)` |
| `levelty` | — | `4` | レベルの型（先頭のレベル引数にのみ出現） |
| `dcell` | `<k> (<key> <0\|1>)^k` | `54` 連鎖 | 連言セル（`k=0` は定数 `1`、`0` は反転 `¬i`、`1` は正 `i`） |
| `dim` | `<k> <cell_1> ... <cell_k>` | `55` 連鎖 | 選言の次元／面（`k=0` は定数 `0`） |

### 3.2 コア項（F1）

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `var` | `<key>` | `1` | 束縛変数の参照 |
| `univ` | `<lvl>` | `3` | `type <lvl>` |
| `u32` / `bool` / `nat` | — | `5` / `6` / `34` | 組み込み基底型 |
| `true` / `false` | — | `7` / `8` | `bool` リテラル |
| `num_u32` | `<n>` | `2` (`y=0`) | `u32` リテラル（`0 <= n < 2^32`） |
| `num_nat` | `<dec>` | `2` (`y=nat`) | 任意精度 `nat` リテラル（10 進文字列そのまま。`10^9` 分割を露出しない） |
| `pi` | `<key> <dom> <cod>` | `11` | 依存関数型 `∀ (x : dom) -> cod` |
| `pi_lvl` | `<key> <cod>` | `17` | レベル多相スキーマ `∀ (u : level) -> cod` |
| `pi_row` | `<key> <dom> <cod> <k> (<eff> <ty_or_0>)^k` | `11` + `94` + `95` | 効果行付き関数型 |
| `lam` | `<key> <dom> <body>` | `12` | ラムダ（レベル抽象では `<dom>` に `levelty`） |
| `app` | `<f> <a>` | `10` | 適用（レベル適用も `<a>` に `lconst`/`lvar`/`lmax` を渡す） |
| `sig` | `<key> <named:0\|1> <dom> <cod>` | `46` | 依存組型（`named=1` はラベル付き組） |
| `pair` | `<a> <b> <ty>` | `47` | 組 `(a, b) : ty` |
| `proj` | `<p> <0\|1>` | `48` | 射影 `p.0` / `p.1` |
| `cases` | `<motive> <no> <yes> <b>` | `79` + `53` | `bool` 帰納法 |
| `ind` | `<nm> (<mot> <sum>)^nm <nc> <meth>^nc <target>` | `51` + `53` | 和型帰納法 |

### 3.3 パス・cubical 演算（F1 + F2）

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `path` | `<carrier> <a> <b>` | `36` (`z≠0`) | パス型（`carrier` は型または面なし `plam` の型線） |
| `refl` | `<a>` | `36` (`x=0, z=0`) | `refl a` |
| `plam` | `<key> <face_or_0> <body>` | `64` | 点によるパス `\| i [face] -> body` |
| `papp` | `<p> <left> <right> <dim>` | `65` + `66` | 中立パスの点 `p r`（両端付き） |
| `pelim` | `<motive> <method> <proof>` | `39` | パス帰納法 `elim` |
| `transp` | `<key> <line_body> <face_or_0> <x>` | `76` + `64` | `transport` |
| `comp` | `<a> <key> <x> <k> (<face> <body>)^k` | `77` + `78` + `61` | 均質合成 `comp` |

### 3.4 貼り合わせ型・`ua`（F2）

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `equiv_id` | `<t>` | `85` (`y=0, z=0`) | 恒等同値 `t ≃ t` |
| `equiv_line` | `<t> <line>` | `85` (`y=0, z=64`) | 型線から誘導される同値 |
| `equiv` | `<t> <f> <g> <s> <c> <d>` | `85` + `53` 連鎖 | 明示的同値（写像と 4 証明） |
| `glue` | `<a> <k> (<face> <equiv>)^k` | `84` + `61` | 貼り合わせ型 `Glue` |
| `glue_el` | `<base> <ty> <k> (<face> <pt>)^k` | `86` + `61` | 貼り合わせ要素 |
| `unglue` | `<x> <a> <k> (<face> <equiv>)^k` | `87` + `61` | `unglue` |

### 3.5 数と順序（Lyren 固有規則）

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `add` | `<a> <b>` | `68`（または `sumterm <prod> <coeff> <rest>`） | 自然数の和（Q5 参照） |
| `mul` | `<a> <b>` | `69` | 自然数の積 |
| `order` | `<x> <y>` | `70` | 順序型 `x <= y` |
| `bound` | `<order> <given_or_0>` | `72` | 数え上げによる順序証明 |
| `joint` | `<a> <b>` | `73` | 順序証明の和 |
| `scaled` | `<a> <b>` | `74` | 順序証明の積／数倍 |
| `refuted` | `<motive> <proof>` | `75` | 不可能な順序の反駁 |
| `natrec` | `<motive> <zero> <step> <n>` | `71` + `53` | 自然数帰納法 |

### 3.6 宣言（主張）

宣言行はノード ID を持ち、以降の項から定数（`opaque`・`sum`・`ctor`）として参照されます。
末尾の `[label]` は表示用の任意トークン（空白なし UTF-8、または省略）で、意味論には関与しません。

| 命令 | 引数 | 対応する現行タグ | 意味 |
| --- | --- | --- | --- |
| `def` | `<claim> <value> [label]` | `31` + `19` | 透過定義（`value : claim` を検査） |
| `def_lvl` | `<lvl> [label]` | `31` + `19` (`claim=4`) | レベル定義 |
| `def_split` | `<shared> <c1> <v1> <c2> <v2> [label]` | `31` + `19` + `28` + `29` | 2 節オーバーロード定義 |
| `opaque` | `<claim> <body> [label]` | `67` (`x≠0`) | 不透過定義（証明本体 `body` 必須。`0` は拒否） |
| `sum` | `<params> <family> [label]` | `49` | 和型の宣言（構成子群の直前に配置） |
| `ctor` | `<sum_id> <type> [label]` | `50` | 構成子の宣言（パス構成子も `<type>` が `path` で終わるだけで同一） |
| `sumgroup` | `<ns> <s_1>..<s_ns> <nc> <c_1>..<c_nc>` | `49`/`50` のグループ | 相互再帰グループの確定と構成子順の固定 |

> **ポイント:** `def` 自体は透過定義なので、Lyren のカーネルと同様に展開済みの正規形だけが後続の項に現れます
> （`def` の ID を後続項から参照することは不正として拒否する）。一方 `opaque`、`sum`、`ctor` の ID は
> 定数として後続の項から参照できます。これにより「展開の仕方の食い違い」や「循環定義」を構造的に排除できます。

---

## 4. Lyren 側での実装見込み（S0）

カーネル本体（`kernel.lyr` 等）は **1 行も変更せず**、elaboration 完了後・カーネル実行前（あるいは実行後）の
独立した書き出しパス（約 180〜250 行の S0）で実装できます。

1. **到達可能性マーク**: アリーナ上の `31` / `49` / `67`（と `49` に連なる `50`）を起点に、
   カーネルが参照する子フィールドだけを辿り、ビット配列または一時テーブルにマークする。
   （`32` 保存呼び出し、`60`、`18`、`21`、`14`、`25`、`27`、`92` は辿らない）
2. **DAG 順の書き出しと ID 割当て**: アリーナは基本的に下から上へ生成されるため、
   再帰的ポストオーダー（メモ化済み `addr -> export_id` テーブル付き）で書き出せば、
   必ず「全参照 `< id`」の密な連番になる。相互和型グループは `sum` 群の family を先に書き出して
   各 `sum` に ID を割り当て、その後に各 `ctor` と `sumgroup` を書き出す。
3. **カーネルの判定と組み合わせる**: `lyr check --dependent --export <file>` のように、
   カーネルが受理したときだけ書き出す（あるいは版0 のように判定行を別チャネルに置く）形にすれば、
   未受理のユニットが誤って証明書扱いされる事故も防げます。

---

## 5. Lyren 側と事前に相談したい 6 つの論点

形式を確定する前に、Lyren 側の方針と噛み合わせる必要がある設計判断です。

| # | 論点 | 選択肢 | 本案の推奨と理由 |
| --- | --- | --- | --- |
| **Q1** | **束縛変数の表現** | (a) 一意な `key` ID（Lyren 内部と同じ）<br>(b) de Bruijn インデックス | **(a) 一意な `key` ID**。S0 書き出し側でシフト／再番号付けが不要になり実装が最小・低バグ。検査器側ではスコープ検査を必須にするだけで済む |
| **Q2** | **usage・波括弧・組ラベルの扱い** | (a) 完全に落とす（健全性理論と同じ）<br>(b) `key` の `<flags>` に載せ、検査器側が無視／検査を選べるようにする | **(b) 任意フラグとして載せる**（または相談次第で (a)）。Lyren 自身の `recheck` 比較で usage / braces まで検査したい第2検査器にも対応でき、健全性証明側（`--f1`）は安全に無視できる |
| **Q3** | **保存された呼び出し（タグ `32`）** | (a) 書き出さない<br>(b) オプションフラグ時のみ別セクションで出力 | **(a) 書き出さない**。値が述べられた型を持つこと（無矛盾性）には不要で、「項と主張だけ」の原則に沿う |
| **Q4** | **多モジュール unit の扱い** | (a) 依存モジュールをトポロジカル順に結合した 1 本の自己完結ファイル<br>(b) モジュール参照＋ハッシュで分割 | **(a) 自己完結ファイル**（段階2・3 の独立検査器が外部キャッシュを一切信用せず 1 ファイルだけで完結できる）。将来大規模ライブラリ向けに (b) を拡張余地として残す |
| **Q5** | **算術式の表現** | (a) 通常の `add` / `mul` として出す<br>(b) カーネルの多項式表現（`68` = `prod * coeff + rest`）を保つ | **(a) `add` / `mul` に統一**（または `68` をそのまま `sumterm` として出す）。どちらもカーネル側の正規化で同じ値になるが、形式の単純さでは `add`/`mul` が有利 |
| **Q6** | **CLI の入口** | (a) `lyr check --dependent --export <path>`<br>(b) 独立サブコマンド `lyr export <unit>` | **(a) `lyr check --dependent --export <path>`**。ドライバのモジュール結合（`let env.module := ...`）をそのまま通せるため、今の「module を使う 34 件」の問題も同時に解消する |

---

## 6. Lyren 向け相談ドラフト（GitHub Issue / Discussion 用・英語）

以下は `ubugeeei-prod/lyren` に相談を投げる際のドラフトです（送信前に Q1〜Q6 の希望と最新コミットを確認して調整します）。

```markdown
Title: Proposal / discussion: minimal "terms and claims only" export format for independent checkers

Hi! As part of the external soundness effort (`lyren-soundness`), we built an independent
Lean 4 second checker (`recheck`) and wired it to a verified Lean checker (`recheck --f1`,
which currently verifies 136 of the 208 single-file accepted tests in `tests/soundness/kernel`
and `tests/dependent` with zero false rejections).

Right now, `recheck` relies on a local 134-line patch (`//compiler:export`) that dumps raw
arena records (`lyren records 0`). That was great for bootstrapping, but it leaks arena
byte addresses, reader/elaborator records (`14`, `18`, `21`, `25`, `27`, `60`, `92`), and
saved calls (`32`), and cannot export the 34 multi-module test units since it bypasses the
driver's module assembly.

Following the three rules in `tests/soundness/sources/small_kernels.md` and
`tests/soundness/sources/lean.md#files-and-replay`:
1. Export terms and statements alone, and nothing derivable.
2. Give each node/name one meaning for the whole file by a dense sequential ID (strict DAG
   order, no forward references—even for mutual sums, by emitting `sum` families before
   `ctor`s and closing with a group declaration).
3. Fail on any unknown line/opcode/ID/trailing input, and terminate with an explicit count
   of nodes and checked declarations (`end <nodes> <decls>`).

Before writing a prototype or PR, I'd like to align with you on a few design choices:

1. **CLI entry point:** Would `lyr check --dependent --export <path>` (running after the
   driver assembles imported modules, emitting only on kernel acceptance, without modifying
   `kernel.lyr`) fit Lyren's CLI design, or would you prefer a separate subcommand/binary?
2. **Binders:** Should v1 keep unique binder key IDs (simple post-order emission in S0, no
   shifting) or convert to de Bruijn indices?
3. **Usage / braces / pair labels:** Should v1 omit them (sufficient for soundness/consistency
   checkers) or include them as explicit flags on binder keys so an independent checker can
   optionally verify usage and implicit-argument rules too?
4. **Saved calls (`32`):** Is it fine to omit them from v1 (since they are not needed to
   verify that each declaration's value inhabits its claimed type)?
5. **Multi-module units:** Is a self-contained single-file export (topological closure of
   imported modules, zero external cache trust) the right default for v1?
6. **Arithmetic terms:** Plain `add`/`mul` + decimal `num_nat` (dropping the `10^9` split-limb
   encoding), or keeping the kernel's `prod * coeff + rest` node directly?

Happy to share the full opcode table and a small S0 emitter sketch once we agree on the
shape!
```
