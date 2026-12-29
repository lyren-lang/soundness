# Lyren kernel 健全性証明ロードマップ

[Lyren](https://github.com/ubugeeei-prod/lyren)の依存型検査器（`lyren/compiler/dependent/`、以下
kernel）が健全であることを、Leanで証明するための計画です。何を証明するのか、どの順で進めるのか、
各段階が何をもって終わりなのか、証明しても何が仮定として残るのかを書きます。

- ファイル名と章番号は、断りがなければLyrenのリポジトリのものです。
- Lyrenのコードと仕様は`c84a646323`（2026-12-29）で読みました。mainは速く動くので、実行して
  確かめるときは必ず最新のmainを使います（[8節](#8-lyrenの版の扱い)）。
- 期間の見積もりは、根拠がないので書いていません。規模の目安だけ[9節](#9-規模と危険)に書きます。

## 目次

1. [今どこにいるか](#1-今どこにいるか)
2. [何を証明するのか](#2-何を証明するのか)
3. [方針と、その理由](#3-方針とその理由)
4. [今あるもの](#4-今あるもの)
5. [段階](#5-段階)
6. [Lyren独自の規則](#6-lyren独自の規則)
7. [Kubusについて](#7-kubusについて)
8. [Lyrenの版の扱い](#8-lyrenの版の扱い)
9. [規模と危険](#9-規模と危険)
10. [証明しても残る仮定](#10-証明しても残る仮定)
11. [決めたことと、残る問い](#11-決めたことと残る問い)
12. [次の一歩](#12-次の一歩)
13. [出典](#13-出典)

## 1. 今どこにいるか

**F1（`ua`・`hcompU`・高階の和型を除いた範囲）と、Kubus 土台上の F2 コア（`ua`・Glue・`hcompU`・1D/2D 高階和型・`Nat`/`Bool`/`Le`/`U32`・`1 ≤ 0`・一般の `a > b`・`true ≠ false`）について、目標の定理と段階 7 の `Bool`/`Nat`/`U32` canonicity を証明済みです。**
Lyren のテスト・依存例・標準証明ライブラリ `std/proof` の全 **943 件**を CI で自動検査し、`recheck --f1` で **151 件**、`recheck --f2` で **61 件**の計 **212 件**を証明付きで検証済み（誤拒否 0 件、ロックファイルで回帰検知）。規則対応表は [docs/rules-correspondence.md](rules-correspondence.md)、台帳は [docs/ledger.md](ledger.md)、Lyren 側 CI 統合ガイドは [docs/lyren-ci-integration.md](lyren-ci-integration.md) にまとめています。

| 段階 | 内容 | 状態 |
|---|---|---|
| 0 | 他の検査器で見つかった規則の誤りを、Lyrenに当てる | **完了。** 19件すべてを調べた。該当した1件（Glueのtransport、[#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）はLyren `8449cd2fa9`で修正・クローズ済み（`probes/glue/`も更新済み）。18件は該当しない |
| 1 | 規則を一つのLeanの定義にまとめる | **完了条件達成。** F1規則集（`LyrenSoundness/F1/`）＋F2コア（`KubusCore`＋`LyrenSoundness/F2/`）に加え、[docs/rules-correspondence.md](rules-correspondence.md)に`derive_step`・`convertible`・`moved_at`・`composed_at`全分岐の1対1対応表（対応規則／範囲外印）を完成 |
| 2 | 検査済みの項の書き出しと、二つ目の検査器 | **完了条件達成。** `tests/`＋`examples/dependent/`＋`std/proof/`の全943件（`recheck/assemble.py`で多モジュール展開、`not exported = 0`）で食い違い0件（両方受理232件、`--claims`フォールバック0件）。狙い撃ち攻撃（`recheck/targeted.py`・49規則・3,201件）で`derive_projection`の射影番号≥2未検査を発見し[#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)で報告。`recheck --f1`で151件を証明付き検証。v1書き出し形式（`lyren export 1`）を[docs/export-v1-proposal.md](export-v1-proposal.md)にまとめ[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)で相談済み |
| 3 | `ua`を除いた範囲（F1）の無矛盾性と、証明付き検査器 | **完了。** Mathlibなしの集合モデルでF1全体の無矛盾性（T1：`consistent_le`等）を証明し、導出を返す検査器（T2：`checkUnit_sound`）と目標定理（`checker_consistent`）を証明済み。標準3公理のみで、`sorry`なし |
| 4 | 土台にするKubusの監査 | **完了。** モデルのビルドと公理の検査はCIで成功。定理の文を読み、気づいた点を書いた。判定の比較は最初の15個が一致 |
| 5 | 全体の無矛盾性と検査器（F2） | **コア完成・接続済み＋モデル本体の残差4領域をKubusモデル上で証明完了。** `LyrenSoundness/F2/`（`Core.lean`＋`NumbersBridge.lean`）と`audit/Audit/F2Sound.lean`で`1 ≤ 0`・任意の`a > b`・`Numbers.refuted`・`true ≠ false`の無矛盾性を標準3公理のみ・`sorry`なしで証明済み。レベル多相の単相化＋`pelim`＋`natrec`＋`U32`を含む`recheck --f2`で実Glue/HITユニット61件を証明付き検証（誤拒否0件）。さらに`audit/Audit/F2Model/`（`Discrete.lean`・`StrictId.lean`・`IndexedMutual.lean`・`HigherHIT.lean`）で、多項式算術・順序型（離散前層）、CCHM 9.1 厳密`Id`＋`J`、厳密`Id`による添字族フォード化＋相互再帰和型、商HIT（hub-and-spokes＋2D `flat`）の4領域すべてをKubusのcubical setsモデル（`Model.Fib`）上で直接証明済み（`sorry`なし・標準3公理のみ）。残る作業はこれら新構文を`KubusCore`構文・`Kernel.checkSig`・`Model.Sound`/`Whnf`へ配線するフォーク拡張のみ |
| 6 | CIで必須の検査にする | **このrepo側完了（Lyren側ゲート化は[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)合意待ち）。** `std/proof`＋`examples/dependent`＋`tests/`全943件のCI検査、3種の回帰ロックファイル（`accepted.txt`・`f1_verified.txt`・`f2_verified.txt`）、台帳[docs/ledger.md](ledger.md)＋自動検査[tools/check-ledger.sh](../tools/check-ledger.sh)、`check.yml`（22件フィクスチャ）・`audit.yml`（`F2/**`監視）・`probes.yml`、およびLyren側CI統合ガイド[docs/lyren-ci-integration.md](lyren-ci-integration.md)を完成 |
| 7 | canonicity、正規化、usage | **F2の`Bool`/`Nat`/`U32` canonicityを証明済み。** `audit/Audit/F2Sound.lean`で`canonicity_bool`・`canonicity_nat`・`checker_canonicity_u32`（標準3公理のみ、`sorry`なし）を証明済み。正規化・usage消去は未着手 |

証明済みの定理は[README](../README.md#what-is-proved)に一覧があります。

## 2. 何を証明するのか

### 2.1 目標の定理

「kernelが健全」という言葉を、証明できる形に直すと次の3つになります。

| | 主張 | 何についての主張か |
|---|---|---|
| **T1 理論** | 規則だけを使って、空の型`1 ≤ 0`の閉じた項は導出できない | Leanで定義した規則 |
| **T2 検査器** | 検査器が受理した宣言には、規則による導出がある | Leanで書いた検査器 |
| **T3 対応** | その検査器に渡したものは、`lyr`が受理した宣言と同じである | 書き出しと読み込み |

T1とT2を合わせると、目標の定理になります。

> このrepoの検査器が受理したunitでは、どの閉じた項も`1 ≤ 0`を証明しない。

Lyrenには空の和型がなく、`1 ≤ 0`が空の型の役をします。`true = false`などの他の偽の命題は、
帰納法で`1 ≤ 0`に帰着できます。

T3は証明しません。「ソースに書かれた主張」と「kernelが見る項」の対応はelaboratorの仕事で、
kernelの健全性とは別の問題だからです。その代わり、書き出しの形式を単純にし、検査した主張を
人が読める形で表示し、二つの検査器の判定を比べることで支えます（段階2）。

### 2.2 このロードマップの外にあるもの

`12-kernel.md`の「Soundness obligations」は、ほかにも次のことを求めています。

| 義務 | 扱い |
|---|---|
| 弱化、代入、変換の合同性、文脈の保存 | T1とT2の途中で必要になる。段階1、3、5 |
| 型保存、`nat`と`bool`のcanonicity | 段階7 |
| 正規化と、変換の決定可能性 | 段階7。目標の定理には不要（[3.3](#33-正規化の証明を待たない)） |
| 実行時の型保存、権限、資源、並行性 | 対象外。next方言の検査器と実行系の話で、別の計画が要る |
| 消去とコード生成の正しさ | 対象外。同上 |
| Tonoの探索と証明書 | 対象外。kernelを通る証明は目標の定理で守られる |

### 2.3 原理的な限界

- **完全な自己証明はできません。** ゲーデルの第二不完全性定理により、Lyrenの無矛盾性は、Lyrenより
  強い理論の中でしか証明できません。ここではLeanとその公理を信じます。
- **テストは証明になりません。** 攻撃テストやLean Kernel Arenaの移植は、既知の誤りがないことを
  示すだけです。chapter 12も「有限のテストや自己ホストの不動点は、これらの主張を保証しない」と
  書いています。

## 3. 方針と、その理由

### 3.1 証明はLeanで書く

Lyrenには、Lyren自身の依存方言で書いた小さなモデルがあります（`judgments.md`）。しかし、その
モデルが正しいと言えるのは、Lyrenの検査器が正しい場合だけです。chapter 12は「循環した
自己正当化」を証明として認めていません。そこで、Lyrenとは独立な証明支援系を使います。Lean 4を
選んだのは、集合論のモデルを作れるMathlibがあり、同じ系統の理論を扱うKubusがあるからです。

### 3.2 今のkernelのコードは直接証明しない

kernelは、バイト列の上の番号付きの記録を、S0という低水準の方言で操作するプログラムです。
約4,780行あり、そのうち約3,170行をelaboratorと共有しています（`trusted.md`）。これをそのまま
証明するには、S0の意味論、メモリの配置、記録の不変条件を先に形式化しなければなりません。

代わりに、**検査済みの項を書き出し、Leanで証明した検査器が調べ直します。** kernelにバグがあっても、
間違った項はLean側で拒否されます。Coqに対するMetaCoq、Leanに対するLean4Leanと同じ考え方です。
代償は、検査が2回になることと、T3の対応を証明の外に置くことです。

### 3.3 正規化の証明を待たない

「変換の検査が必ず止まる」ことの証明は、型理論のメタ理論で最も重い部分です。cubicalな型理論に
ついては、Cartesianの流儀で2021年に証明されたばかりで、Lyrenと同じDe Morganの流儀で
機械検証されたものは見つかっていません。

しかし、目標の定理には要りません。必要なのは「検査器が使う一歩一歩が、どれも規則で正当化される」
ことだけです。止まらない検査は、燃料が尽きた時点で拒否します。これはkernelがE39でしていることと
同じです。拒否が増えても、間違ったものを受理することにはなりません。

### 3.4 最初の定理は`ua`を除いた範囲で取る

`ua`、型の間の箱、高階の和型を使わないunitだけを対象にした定理を、先に完成させます。
理由は2つあります。

- **Lyren独自の規則がここに集まっている。** 数の正規形や順序の証明は、他の論文や証明を借りられず、
  誤りがあるなら最も怪しい部分です（[6節](#6-lyren独自の規則)）。
- **モデルが軽い見込みである。** `ua`がなければ、型を集合、pathを等式と読む普通のモデルで足りる
  可能性があります。これは仮説で、段階3で最初に確かめます。

### 3.5 cubicalの部分はKubusを土台にする

path、transport、composition、Glue、高階の和型のモデルを一から作るのは、大きな仕事です。
[Kubus](https://github.com/mitschabaude-bot/kubus)は、Lyrenと同じ論文に従う理論について、
無矛盾性と検査器の健全性をLean 4で証明したとしています。これを土台にし、Lyrenとの差を足します。
確認できたことと、まだのことは[7節](#7-kubusについて)にあります。

## 4. 今あるもの

### 4.1 Lyren側

| もの | 使えるところ | 足りないところ |
|---|---|---|
| `12-kernel.md`、`47-glued-types.md`、`11-levels.md` | 規則がほぼ書いてある | 説明文と式が混ざっていて、証明の対象になる一つの規則集ではない |
| kernel | 型の規則が`derive_step`に、項の形ごとに並んでいる | 共有コードの誤りは、elaboratorとkernelが一緒に見逃す |
| `trusted.md` | 何を信じているかが、欠陥の例と一緒に書いてある | 「規則の無矛盾性は未証明」と明記されている |
| `judgments.md`のモデル | 関数とboolの解釈がLyrenの中で通っている | kernelの記録とつながっていない。Lyren自身に依存する |
| suite 20、56、70 | 壊した証拠、面の代数、攻撃プログラム | テストであって証明ではない |
| Arenaの移植（[#6846](https://github.com/ubugeeei-prod/lyren/pull/6846)） | Leanの検査器との判定の違いが46件に整理された | 同上 |

### 4.2 このrepo

| もの | 内容 |
|---|---|
| `LyrenSoundness/Numbers/` | 数と順序の規則と、その証明 |
| `LyrenSoundness/SetModel/` | Mathlibを使わない集合のモデル（段階3の1：関数、組、宇宙、path、システム、Kan演算）と無矛盾性 |
| `LyrenSoundness/F1/` | 段階3の本体。F1全体の規則集、集合モデルと無矛盾性（T1：`Sound.lean`）、導出を返す証明付き検査器（T2と目標定理：`Checker.lean`）、実行例（`Examples.lean`） |
| `LyrenSoundness/Base.lean` | Kubusから使う名前の窓口 |
| `LyrenSoundness/Axioms.lean` | 各定理が依存する公理の検査。`sorry`が混ざるとビルドが失敗する |
| `audit/` | Kubusのモデルをビルドし、定理の文と公理を確かめる |
| `probes/`、`tools/probe.sh` | Leanで書いた規則と、実際のkernelの判定を比べるプログラム。`probes/glue/`と`probes/sums/`は段階0の再現 |
| `recheck/` | 二つ目の検査器（段階2）。Lyrenの書き出しを読み、宣言を一つずつ調べ直す。`--f1`では`F1Bridge.lean`経由で`LyrenSoundness/F1/Checker.lean`に渡し、証明付きで検証する。Lyren側の書き出しは`recheck/export.patch` |
| `tools/recheck.sh` | Lyrenのテストを両方の検査器に通し、判定を比べる |

## 5. 段階

```text
0 規則の点検 ─┬─ 1 規則集 ──┬─ 3 uaなしの定理 ───┬─ 5 全体の定理 ─ 6 必須の検査に
              │              │                      │
              └─ 2 書き出し ─┘   4 Kubusの監査 ────┘        7 canonicityなど（並行可）
```

以下で **F1** は`ua`、型の間の箱、高階の和型を除いた範囲、**F2** は全部を指します。

### 段階0: 既知の誤りを先に当てる

**目的:** 証明を始める前に、規則そのものの矛盾を安く見つける。

Kubusの作者は、モデルを作る途中で自分たちの規則の誤りを見つけ、記録しています。`model/README.md`に
14件（1〜6、P1〜P7、P9）、`docs/metatheory.md`と`docs/inductive-types.md`にさらに5件（P8、P10、P11、
M4、M5）あります。KubusのREADMEは17件と書いていますが、記録を数えると19件です。うち3件は矛盾（任意の型の項が作れる）で、残りは「モデルで正当化できない」
規則でした。同じ論文に従うLyrenにも、同じ誤りがありうるので、1件ずつ当てます。

| Kubusの記録 | 誤り | Lyrenでは |
|---|---|---|
| 1 | `unglue`が同値を持たず、別の同値と混ざる（矛盾） | 該当しない。記録87は型と側面をすべて持つ（`glue.lyr`の`unglued`） |
| 5 | `unglue (glue …)`の計算が、同値の一致を確かめない（矛盾） | 該当しない。`unglued`は、要素の型が変換で一致するときだけ基底を取り出す |
| P1 | 構成子の境界を、その構成子自身の規則を使って検査する（矛盾） | 該当しない。kernelは、検査を終えた構成子にだけ型を与える（`kernel_sums.lyr`の`derive_constructor`と`verify_constructors`）。`probes/sums/`の2つが拒否される |
| P2 | 境界で前の構成子に渡す引数の型が、等しいと確かめられていない | 該当しない。端は普通の型付けで検査され、型が違えばE37（`probes/sums/end_takes_another_type.lyr`） |
| 6 | Glueの線が面`f`の上で一定でも、中の型の線は`f`の上で動きうる | **該当する。** 間違った等式は見つかっていない（下）。[#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)で報告済み |
| 3 | 型の付いていない`lam`は、集合のモデルで解釈できない | 該当しない。kernelの関数の記録（12）は定義域を持つ |
| 4 | levelに上限がないと、Leanの中の一つのモデルで扱えない | 規則の誤りではない。証明の設計の問題で、[11節](#11-決めたことと残る問い)の「levelの上限」で扱う |
| 2 | Glueの型が型であることから、中の型と同値が整っているとは言えない | 該当しない。kernelにそういう逆向きの規則はない。Glueの型に出会うたびに、中の型と各側面の同値を検査する（`kernel_glue.lyr`の`derive_glued`） |
| P6、P9 | 境界が成り立つ面の上で、構成子や箱の上の`elim`とtransportが、型の合わない引数を使う | 該当しない。kernelには「面の上での判定」がない。面の各セルの端点を代入してから検査するので、点は端に、箱は側面に計算されている |
| P3、P8、P11 | 宣言の検査を、構成子を削った宣言の上で行う | 該当しない。構成子の入力の型は、宣言中の和型を中身として持つだけで、それを使って計算できない（`kernel_sums.lyr`の`misplaced`）。端は入力と前の構成子だけで作る（`higher.lyr`の`misfit_end`）。`probes/sums/`の2つが拒否される |
| P4、P5、P7、P10 | 規則が、引数の列を項の形から読む | 該当しない。`elim`のmethodの列は、構成子と同じ数のリンク（53）であることを確かめる（`verify_methods`）。構成子の引数は適用の記録で、列の項がない |
| M4 | `unglue`とGlueの要素が、同値について合同である必要がある | 誤りではなく、Kubusの規則の不足。Lyrenの変換は、側面の同値も比べる（`same_unglued`、`same_element`） |
| M5 | 「線の全体で成り立つ面」が、次元の代入と文字どおりには交換しない | 誤りではなく、導出を代入で保つための書き方の問題。kernelは導出を持たず、代入のたびに計算し直す |

「該当しない」は、`f993c849b`のコードを読み、プログラムで試した結果です。証明ではありません。
P3からP10、M4、M5は、Kubusが規則を「導出」として書いたために生じたものです。kernelには
当てはまりませんが、段階1でLeanの規則集を書くときには、Kubusが足した前提をそのまま引き継ぎます。

**Glueのtransportの件。** `296b80d43`（2026-12-30）で読み、同じ版で実行して確かめました。
`probes/glue/`のプログラムは、その後の`99ecddf3b1`でも同じ判定です。

CCHMのtransportは、型の線が面`f`の上で一定であることを前提にします。Glueの型は、側面が
成り立つところでは側面の型`t`そのものになるので、「Glueの線は`f`の上で一定だが、中の型`b`は
`f`の上で動く」ことがありえます。Kubusはこの場合に、中の型を`transp`で運ぶ規則が型の付かない項を
作ることを見つけ、側面付きの`comp`で運ぶように直しました。Lyrenの`moved_glued`は、中の型の線を
同じ面`f`のまま運びます（`glue.lyr`の`let y := moved b bases f start`）。

*この形の入力は、Lyrenのプログラムから作れます。* プログラムは面を書けませんが、kernelが面を
作ります。型の間のpathどうしのpathをつなぐと、kernelはpathの型の中の箱を計算し
（`composition.lyr`の`composed_path`）、側面の端が`refl`である面を、結果のpathの「一定だと
分かっている面」にします。

```lyren
let still     : light = light := refl
let flat_one  : still = still := refl
let flat_two  : still = still := | i -> refl
let joined    : still = still := trans flat_one flat_two
let with_face : ∀ (x : light) -> x = x := | x j -> transport (joined j) x
```

`joined j`は、kernelの中で次のpathになります。面は`j = 0 ∨ j = 1`です。

```text
| k -> glue {j = 0 -> …, j = 1 -> …, k = 0 -> …, k = 1 -> …} (glue {k = 0 -> …, k = 1 -> …} light)
```

面の上では外側のGlueの型は`light`で、線は一定です。中の型`glue {k = 0 -> …, k = 1 -> …} light`は
`k`で変わり、`light`と変換で等しくありません。`transport (joined j) x`は、この線に沿った面つきの
transportです。kernel自身のtransportの規則は「面の各セルで線が変わらない」ことを求めますが
（`kernel_paths.lyr`の`verify_constant`）、`moved_glued`が中の型について作るtransportは、これを
満たしません。

*確かめたこと。*

- `moved_glued`の入口で、面の各セルの上で中の型の線が変換で一定かを調べ、一定でなければtransportを
  止める検査を足した`lyr`を作りました（`probes/glue/stay_where_the_inside_moves.patch`）。この`lyr`では
  上のtransportが止まり、mainでは計算が進みます。
- mainでは、面つきのtransportと、面のない同じtransport（`transport (plain (joined j)) x`）が、`refl`で
  等しいと認められます。面は、プログラムから見える結果を変えていません。
- 端を偽った`on = off`は拒否されます（E38）。
- 検査を足した`lyr`と、mainの`lyr`で、Lyrenの依存型のテストと例816件（`tests/dependent`、
  `tests/soundness/kernel`、`examples/dependent`、`std/proof`、evidenceのpathsとsums）を
  `lyr check --dependent`に通すと、判定（受理281件、拒否535件と、その最初のエラー番号）は
  すべて同じでした。この範囲のテストは、この計算に依存していません。
- `ua`で作ったpath（`joined.lyr`の`swapped`）の上で同じことをすると、面の有無に関係なくE39に
  なります。重い例では、kernelは先に資源の限界で拒否します。

*間違った等式は見つかっていません。ないことも示せていません。* コードを読んだ限りでは、次の理由で
害が隠れています。

- 面の上で線が一定になる道は2つです。側面が線の全体で成り立つか、Glueの型どうしが部品ごとに
  等しいかです（`same_glued`）。後者なら中の型も一定です。
- 前者では、`moved_glued`は「`x`を側面の型の中で運んだ点」を結果にします（`kept_points`）。中の型で
  運んだ値`y`は箱の底にしか現れず、その面では側面が先に選ばれて捨てられます。
- kernelが面を作る他の場所（transportの途中の`r = 0`や`r = 1`）では、線全体が文字どおり一定に
  なり、この形になりません。高階の和型の`flat`が付ける面は、methodが返す型の四角がGlueの型で
  あれば、同じ形への別の道になりえます。その例は作っていません。

これは読んで追った議論で、証明ではありません。「側面が先に選ばれる」ことは、側面の並び順に
依存しています。

*証明への影響。* この計算規則の右辺は、面の上で型の付かない部分項（一定でない線に沿った面つきの
transportと、一定でないのに一定だとするpath）を含みます。Kubusが`transpGlue`を直したのと同じ
理由で、このままの形ではモデルで正当化できません。道は2つあります。

- **Lyrenを直す。** Kubusと同じく、中の型を「`unglue`した側面を付けたcomposition」で運ぶ。または、
  上の検査を入れて、この場合はtransportを止める。後者は18行で、上の816件の判定を変えません。
- **規則集で前提を足す。** Leanの規則集では、Glueのtransportの計算規則に「中の型と写像の線も面の
  上で一定」という前提を付ける。前提がないとき、Lean側の検査器はtransportを止める。kernelより
  受理が減るだけなので、目標の定理には影響しません。

`probes/glue/`の2つのプログラムは、判定（E38での拒否）を固定します。**その後、Lyren `8449cd2fa9`（Refs [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）で2つ目の修正案（中の型が面上で動くときは外側のtransportを中立のまま止める）が取り込まれ、クローズされました。** 最新`main`（`60b33e1075`）で`inside_moves_where_the_line_rests.lyr`がE38で拒否されることを確かめ、`probes/glue/`の期待値を更新済みです（23件中0件誤り）。

**完了条件:** 19件すべてに、`probes/`のプログラムか「該当しない理由」がある。**完了。** #6912も修正・クローズされ、Glueのtransport規則の扱いも確定しました。

### 段階1: 規則を一つの定義にまとめる

**目的:** 「Lyrenの理論」とは何かを、Leanの定義として固定する。T1もT2も、この定義についての定理に
なります。ここが間違っていれば、証明全体が別の理論の話になります。

**やること:**

- 項、型付け、変換、文脈、宣言（定義、`opaque`、和型、和型の組）の規則をLeanで書く。
- Kubusの規則（`KubusCore/Rules.lean`）を出発点にし、Lyrenとの差（[7.3](#73-lyrenとの差)）を
  一つずつ足す。Kubusの項の定義そのものを広げる必要があるので、その時点で`KubusCore`を
  ライセンスと一緒にこのrepoへ写す。
- kernelの`derive_step`の分岐と、変換の規則を一つずつ規則集と突き合わせ、対応表を作る。

**理論から外すもの。** 次のものは受理を減らす向きにしか働かないので、T1では忘れます。忘れても導出が
保たれることは、補題として示します。

| 外すもの | 理由 |
|---|---|
| usage（`@ 0`、`@ 1`、`@ q`） | 入力の使い方を制限するだけで、型と等式を増やさない。消去の正しさは段階7 |
| 効果の行（`u32 / log`） | 同上 |
| 組のラベル | ラベルが違う型を区別するだけ |
| `opaque` | 定義を展開できなくするだけ |
| 入れ子の和型 | kernelは既に、普通の和型と同値写像に直したものを検査している |

**完了条件:** `derive_step`の全分岐と、変換の全規則に、対応する規則か「範囲外」の印がある。

### 段階2: 書き出しと、二つ目の検査器

**目的:** Lean側の検査器に、実際のunitを渡せるようにする。T3を支える。

**やること:**

- `lyr check --dependent`が受理した宣言を、ファイルに書き出す機能をLyrenに足す。これは**Lyren側の
  変更で、ubugeeeiさんの合意が要ります**。
- 形式の原則は、Lyrenの`tests/soundness/sources/small_kernels.md`が他の検査器の失敗から引いた
  結論に従う。項と主張だけを書き、導けるもの（帰納法の規則、引数の数など）は書かない。名前は
  番号で一つの意味に固定する。知らない行があれば失敗する。
- 証明の付いていないLeanの検査器でも、まず動かす。共有コードを持たない二つ目の検査器として、
  それだけで価値がある（Lyrenのissue #12の残り）。
- 書き出したunitの主張を、人が読める形で表示する。T3は「表示された主張がソースと同じか」を人が
  確かめることで支えるため。

**完了条件:** F1に入るLyrenのテスト（`tests/soundness/kernel`、`tests/dependent`）で、二つの検査器の
判定が一致する。違うものには、すべて理由が書いてある。

**今の状態。** Lyrenの`afe362c3ef`（2026-12-30のmain）では、完了条件を満たしています。F1に入る
テストで、こちらに規則がないものは残っていません。ただし書き出しは手元のパッチのままで、Lyrenには
入っていません。使い方と形式の詳細は[recheck/README.md](../recheck/README.md)にあります。

*書き出し。* 手元では`recheck/export.patch`で足しています。単独の検査器（`//compiler:dependent`）の
隣に置く別のプログラム（`//compiler:export`、134行）で、kernelのファイルは変えません。unitを読み、
**kernelが見る直前の記録**を1行ずつ書き、最後にkernelの判定を書きます。記録の意味は解釈しません。
導けるものを書かない、という原則には合いますが、読み手の記録も混ざるので「項と主張だけ」には
なっていません。これは版0で、Lyrenに提案する形式は別に作ります。

このプログラムは、テキストの後ろに「記録のこの場所をこの値に変える」という指示を受け取れます。
変えた後の記録を書き、同じ記録をkernelに見せます。読み手が決して作らない記録について、二つの
検査器に同じものを尋ねるための入口です。

*二つ目の検査器。* `recheck/`にLeanで書きました。Lyrenともこのrepoの証明とも、コードを共有
しません。記録から項を作り（変数の束縛は自分で確かめる）、宣言の値を、宣言が述べる型に対して
調べ直します。知らない行や記録があれば失敗し、規則を持たない部分に出会ったら、受理ではなく
`unsupported`と答えます。**証明はまだ付いていません。** 規則を読んで書き直しただけのプログラムです。

| 理論の部分 | 状態 |
|---|---|
| 宇宙とlevel、levelについて一般の宣言 | 調べる |
| 関数（etaあり）、組（etaあり）、`u32`・`bool`・`nat`とそのリテラル | 調べる |
| `x = y`、`refl`、pathの帰納法 | 調べる |
| 点で与えるpath（面つきも）、型の線、次元（De Morganの正規形） | 調べる |
| transport | 調べる。関数、組、path、構成子の上で計算する |
| composition | 調べる。関数、組、path、順序、`nat`などの上で計算する。入力を持つ構成子どうしの合成は未対応 |
| `opaque`、節が二つある宣言 | 調べる |
| 和型（互いに再帰する組、添字、関数を通る再帰）、構成子、帰納法、厳密な正の検査 | 調べる |
| 数の和と積（多項式の正規形）、順序とその証明、反駁、数の帰納法 | 調べる |
| 効果の行を持つ関数型 | 調べる（型の比較と宇宙だけ。呼び出しはkernelと同じく項にしない） |
| Glue、`ua`、pathを持つ和型 | 未対応。F1の外 |

*テストで比べた結果。* `tools/recheck.sh`が、`tests/soundness/kernel`と`tests/dependent`の831件を
両方に通します。

| 件数 | 内容 |
|---|---|
| 532 | `lyr`がkernelの前（読み手）で拒否する。記録がなく、調べ直すものがない |
| 208 | 両方が受理する（`recheck/accepted.txt`） |
| 55 | kernelは受理し、こちらには規則がない。**全部がF1の外**（Glue 41件、pathを持つ和型 15件、重なりあり） |
| 34 | `lyr`は受理するが、単独のテキストとしては読めない（他のmoduleを使う） |
| 2 | kernelが自分の限界（E39）で止まる |
| 0 | 判定が食い違う |

*壊した記録で比べた結果。* Lyrenのテストには、読み手を通ってkernelで落ちるunitが1件も
ありません。拒否される532件は、どれも記録になる前に終わります。だからテストだけでは、受理する
側しか比べられません。そこで`tools/recheck.sh --mutants N`は、両方が受理した各unitの記録を
N通りに1か所ずつ変え（欄の入れ替え、別の記録を指す、0にする、tagを変える、など）、上の入口から
二つの検査器に同じ記録を見せます。`--mutants 40 --seed 7`の結果は次のとおりです。

| 件数 | 内容 |
|---|---|
| 4634 | 両方が受理する。どちらも読まない欄か、型を保つ書き換え |
| 2817 | 両方が拒否する |
| 844 | kernelだけが拒否する（下の表） |
| **0** | **kernelが受理し、こちらが拒否する** |
| 25 | kernelが判定を出さずに止まる（trapか限界） |

kernelだけが拒否する844件は、スクリプトが理由を次のように分けます。

| 件数 | 理由 | 分け方 |
|---|---|---|
| 566 | 保存された呼び出しの再生（記録32） | 呼び出しの記録を消すと、kernelも受理する |
| 261 | どの宣言からも届かない記録。kernelは全部の記録を見る | その記録を知らないtagに変えても、こちらの判定が変わらない |
| 13 | usage | entryをusageの要求に変える書き換え |
| 4 | 分けられなかった | 一覧が出る |

最後の4件は、こちらの規則では型を保つ書き換えです（束縛のkeyを使われていない別のkeyに変える、
など）。kernelが拒否する理由は**確かめていません**。usageを見ているのだろうと推測していますが、
推測です。

この比較は、kernelの穴を1件も見つけていません。こちらの検査器の間違いは3件見つけ、直しました
（数字の印の読み方が2件と、構成子の並びの終わりの読み方）。

*この比較で分かること、分からないこと。*

- **kernelより調べないことがあります。** usage、波括弧（段階1で理論から外すもの）と、保存された
  呼び出しの再生です。後者は「ソースが述べたこと」には関わりますが、値が述べられた型を持つ
  ことには関わりません。上の566件がこれです。
- **kernelより先まで計算することがあります。** kernelは、usageのある入力が残りの動き方を決める
  ときにtransportを止めます。こちらはusageを見ないので、そこでも計算します。同じ項は同じ結果に
  なるので、kernelが等しいとした二つは、こちらでも等しいままです。逆は成り立ちません。
- **テストが通らない規則があります。** 構成子のtransportと、名前つきの組の上のcompositionは、
  Lyrenのテストに使う例がほとんどなく、書いた規則が確かめられていません。
- **壊し方。** ランダム変異（`--mutants`）に加えて、宣言から到達可能な記録を辿って49種の規則
  （不透過定義の本体欠落・循環偽装、厳密な正性違反、構成子の宇宙超過、帰納法メソッド欠落、
  順序証明・反駁の破壊、パス両端・面の偽装、宇宙レベル引き下げ、範囲外射影など）を狙って破る
  `recheck/targeted.py`（`tools/recheck.sh --targeted`）と、10件の狙い撃ちフィクスチャを
  `recheck/tests/`に追加した。208件への3,201件の狙い撃ち攻撃では、3,122件を両方が拒否
  （`--f1`でも1,665件を両方拒否）、kernel単独拒否は18件すべて保存された呼び出し（32）由来で、
  未説明の食い違いは0件だった。一方、**1件（`proj_oob_index`、`pair_group_as_inputs_twin.lyr`の
  射影番号を`2`に変更）でkernelだけが受理し、`recheck`と`--f1`が両方拒否する差が見つかった**
  （`kernel.lyr`の`derive_projection`が`second b term < 2`を検査しておらず、`terms.component_type`が
  0以外をすべて第2成分として扱うため。`recheck/tests/rejected_proj_index_out_of_range.rec`に固定し、
  [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)で報告済み）。
- **両方が同じ間違いをしていれば、見つかりません。** 二つ目の検査器も、kernelのソースと仕様を
  読んで書いています。

**残っていること。**

1. 書き出しの形式を「項と主張だけ」に絞った版（`lyren export 1`）について、[設計案とLyren向け
   相談ドラフト](export-v1-proposal.md)を作成し、[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)
   でLyren側に相談を出した。返答を待って合意のうえで実装・提案する。
   （多モジュールunitの比較自体は`recheck/assemble.py`で手元完結済み：`60b33e1075`の全48件を展開し、
   4件が新たに両方受理・計212件、41件がF2外の`unsupported`、3件が単一アリーナE39、`apart = 0`、食い違い0件。
   この過程で`recheck/Recheck/Value.lean`の順序束縛変数とペアetaの順序証明無関係も修正した。）
2. （完了）規則を狙って破る記録の生成器（`recheck/targeted.py`、49規則・`tools/recheck.sh --targeted`）と
   10件の狙い撃ちフィクスチャ（`recheck/tests/`、計19件、全件`recheck`・`--f1`ともに一致）を追加した。
   この過程で`kernel.lyr`の`derive_projection`が射影番号`≥ 2`を拒否しない欠落を見つけ、
   [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)で報告した。
3. F2の規則（Glue、`ua`、pathを持つ和型）の`recheck`（非証明）側対応と、入力を持つ構成子どうしのcomposition。
4. （完了）`recheck --claims`の表示を全212受理ユニット（1,823宣言）で検証し、`Show.lean`の2件のバグ
   （2節オーバーロード`tag 29`未対応、`natrec`/`cases`の分岐ペア誤走査による`?0`出力）を修正して
   フォールバック0件にし、`tools/recheck.sh`に自動検査を組み込んだ。
5. （完了）`recheck --f1`（`recheck/Recheck/F1Bridge.lean`）で書き出しを証明付きF1検査器（`LyrenSoundness/F1/Checker.lean`）に接続した。212件の受理テストのうちF1内の143件を証明付きで受理（誤拒否0件・燃料切れ0件）、残り69件はF1外の機能で`unsupported`。`recheck/tests/`の22件（F1/core 19件＋F2 3件）も全件一致。

### 段階3: F1の無矛盾性と、証明付き検査器

**目的:** 最初の完全な定理を得る。

**やること:**

1. **モデルの仮説を確かめる。** `ua`がなければ、次元と面を持つ規則も「何も動かない」と読んで、
   集合で解釈できるはずだ、という仮説です。Kubusのモデルから`ua`を抜いて簡単にできるか、
   一から集合のモデルを書くほうが早いかを、ここで決めます。だめなら、F1から次元を外し、
   `refl`と`elim`だけを残します。
2. **T1。** 各規則がモデルで正しいことを示す。Lyren独自の規則は[6節](#6-lyren独自の規則)の補題を使う。
3. **T2。** 検査器を、受理のたびに導出を返す関数として書く。止まることは証明せず、燃料が尽きたら
   拒否する。

**完了条件:** `sorry`も独自の公理もない定理「検査器が受理したF1のunitから`1 ≤ 0`は出ない」があり、
公理の一覧がCIで検査されている。**この条件は満たしました。**

**1の結果（Leanで証明済み）。** 紙の上で決めた形を、関数（`Π`）、組（`Σ`）、宇宙（`U₀`〜`U₄`、累積あり）、
path（`PathP`と`(i : I) → A`）、システム（`split`、`abort`、`local`、`face`）、Kan演算（`transp`、`hcomp`と
そのCHM計算規則）の範囲でLeanに書き、無矛盾性を証明しました（`LyrenSoundness/SetModel/`）。

- **区間を1点にはできない。** `[i = 0 ↦ true, i = 1 ↦ false]`は、面`i = 0 ∨ i = 1`の上で型の付く
  項で、`i`の値によって違う値を取ります。代入`t[0/i]`の意味も要ります。区間の変数には、Kubusの
  モデルと同じく`0`、`1`、「どちらでもない」の3つの値を割り当てます。
- **その代わり、値は場所によらない集合にできる。** Kubusのモデルは、値を「各段階での値の族」に
  しています。F1では、値をただの集合にし、「どちらでもない」を`0`か`1`に置き換えても項の値が
  変わらないことを、導出についての帰納法で示せました。面は置き換えで真のままなので、側面の選び方も
  ずれません。
- **pathは、両端に共通の値そのものにする。** `x = y`の型を「`x`にも`y`にも等しい元の集合」と
  読み、`| i -> t`を`t`の値、`p i`を`p`の値と読みます。型のない項から値を決められ、etaも
  成り立ちます。
- **transportは何もせず、箱は底の値になる。** 上の不変性から、側面は底と同じ値になります。
  関数・組・path・`(i : I) → A`の上の計算規則（`transpPi`、`transpSigma`、`transpPath`、`transpIPi`、
  `hcompPi`、`hcompSigma`、`hcompPath`、`hcompIPi`）はすべて成り立ちます。
- **Mathlibも不要だった。** Aczelの`PSet`／`ZF`と5段の宇宙の塔（`SetModel/Sets.lean`）を自前で書いたため、
  `lake build`は短時間で通り、`SetModel.consistent`は標準の3公理（`propext`、`Classical.choice`、`Quot.sound`）
  だけに依存します。

**2と3の結果（F1全体のT1・T2、完了）。** `LyrenSoundness/F1/`にF1全体の規則集、集合モデル、
証明付き検査器、実行例を書き、すべてLeanで証明しました。

- **構文と規則（`Syntax.lean`、`Rules.lean`）:** 段階3の1のコアcubical規則に加え、大域定義（透過／`opaque`）、
  引数付きの再帰的な和型（`data`／`ctor`／`dataElim`）、自然数（`Numbers/Forms.lean`の正規形変換`sameNumber`、
  `natElim`のステップ規則と`recur`）、順序型`x ≤ y`（`leRefl`、`leBound`、`leAdd`、`leMul`、`leScale`、
  `leRefute`、証明無関係`leIrr`）、`bool`／`boolElim`、`u32`、`refl`で厳密に計算する恒等型`Id`を含む
  F1全体の規則集を定義しました。
- **T1（`Codes.lean`、`Interp.lean`、`SoundLemmas.lean`、`Sound.lean`）:** `SetModel/Sets.lean`のZF宇宙に
  有限回の不動点（`dataStage`／`dataEl`）を足し、F1の全規則が集合モデルで成り立つことを証明しました。
  順序型`x ≤ y`は`x ≤ y`なら1点集合`{∅}`、そうでなければ空集合`∅`と解釈されるため、証明無関係`leIrr`と
  反証`leRefute`がそのまま成り立ちます。`consistent_le`（`1 ≤ 0`の閉じた項はない）、`consistent_all`
  （`(A : U₀) → A`の閉じた項はない）、`consistent_empty`（構成子のない和型の閉じた項はない）を証明しました。
- **T2と目標定理（`Checker.lean`）:** 燃料付きの双方向型検査器`checkUnit (fuel : Nat) (S : Sig) : Except String (PLift (WfUnit S))`を書き、受理のたびに規則による導出`WfUnit S`を返すこと（`checkUnit_sound`）を
  証明しました。T1と合わせて、`checker_consistent`および`checker_consistent_ok`（「`checkUnit`が受理した
  F1のunitでは、どの閉じた項も`1 ≤ 0`を証明しない」）を得ています。
- **実行例と公理検査（`Examples.lean`、`Axioms.lean`）:** `Examples.lean`では、算術正規形、12章の`cell`と
  `squares`、`leRefute`／`leIrr`、`recur`による`double (n + 2) = double n + 4`、`Id`の対称性と計算規則、
  `PathP`／`transp`／`hcomp`、`bool`、`u32`、`opaque`、`Empty`と`List`（`len [10, 20] = 2`）を含む
  21宣言のunitが`by decide`で受理され、偽の順序（`1 ≤ 0`、`5 ≤ 3`）や`opaque`の展開など5件の不正unitが
  拒否されることを確かめています。`Axioms.lean`の`#guard_msgs`で、すべての定理が`sorry`も独自の公理も
  使わず標準3公理（`checkUnit_sound`は`propext`と`Quot.sound`のみ）にしか依存しないことをCIで検査します。

### 段階4: Kubusの監査

**目的:** 土台を信じてよいかを、自分たちで確かめる。段階1と並行して進められます。

**やること:**

1. `audit/`でモデルをビルドし、定理が`propext`、`Classical.choice`、`Quot.sound`だけに依存することを
   確かめる（CIの`audit`）。
2. **定理の文を人が読む。** 証明の中身はLeanが検査するので、間違いうるのは「何を証明したか」です。
   読むべきものはKubusの`docs/metatheory.md`が挙げています。項の定義、規則（`Meta/Minimal.lean`）、
   無矛盾性の文、検査器の型です。
3. Lyrenのプログラムを手でKubusの項に直し、Kubusの検査器の判定をLyrenと比べる。

**完了条件:** 1が通り、2について「読んだ範囲と、気づいた点」が文書になっている。この条件は
満たしました。2の結果は[7.2](#72-確かめたことと、まだのこと)にあります。

**3の最初の比較。** `ua`で作ったpathの上のtransportが計算する値を、15個の主張にして両方に
通しました（`probes/kan/`の`.lyr`と`.ktt`）。関数、組、引数のある和型、pathを持つ和型の点、
型の間のpathのtransportです。14個は両方が受理し、値を取り違えた1個は両方が拒否します。
Kubusは14個すべてにkernelの証明書を付けました。

書き方の違いが一つ出ました。Kubusのライブラリの`transport`は`comp`で定義されていて、pathを持つ
和型の上では、空の箱が残ります。Lyrenの`transport`にあたるのはKubusの`transp`です。

**使えなかった場合:** Orton–Pittsの公理的な方法で、cubicalなモデルを自分たちで作ります。段階5は
ずっと重くなります。

### 段階5: F2の無矛盾性と検査器

**目的:** `trusted.md`が扱う規則の全体について、目標の定理を得る。

**やること:** 段階3の補題と、Kubusのモデルを合わせ、Lyrenとの差を一つずつ足します。順番は
難しさの低い順です。

1. 恒等型（`refl`で計算する`elim`）
2. 数、順序、数の帰納法
3. 添字付きの族、和型の組、関数を通る再帰
4. `ua`、Glueの要素、型の間の箱（Kubusにあるものと、Lyrenの書き方の対応）
5. 円のような単純な高階の和型
6. `flat`（2次元の構成子）

一つ足すたびに、T1とT2が全体で通る状態を保ちます。途中で規則の誤りが見つかったら、Lyrenに
最小のプログラムと一緒に報告します。

**完了条件:** 目標の定理が、範囲の制限なしに成り立つ。

### 段階6: 必須の検査にする

**目的:** 定理を、動き続けるLyrenについての事実として保つ。

- Lyrenの標準ライブラリとテストの全unitを、証明付きの検査器がCIで調べる。
- chapter 12が求める台帳を作る。定理の文、規則の版、依存、検査器のビルド、使った公理を書く。
- 規則を変えるLyrenの変更には、規則集と証明の変更が伴う運用にする。

**ここまで来て初めて「Lyrenのkernelは健全である」と書けます。** それまでは「このrepoの検査器が
受理したunitについて」の主張です。

### 段階7: chapter 12の残り

段階3の後なら、並行して進められます。

| 性質 | 分かること | 先行研究 |
|---|---|---|
| canonicity | 閉じた`nat`の項は、必ず数に計算される | Huber、Coquand–Huber–Sattler。Kubusにも定理がある |
| 正規化と決定可能性 | E39は資源の限界であり、判定できない問題ではない | Sterling–Angiuli。ただしCartesianで、Lyrenの計算規則とは違う |
| usageと消去 | 消した入力は結果を変えない | Abel–Danielsson–Eriksson。cubicalではない |

## 6. Lyren独自の規則

他の証明を借りられない規則です。段階3で最初に扱います。

| 規則（`12-kernel.md`） | 示すこと | 状態 |
|---|---|---|
| 数を「積の和」の正規形で比べる | 正規形にしても値は変わらない。正規形が一致する2つの数は等しい | 証明済み（`normal_value`、`sameNumber_eq`） |
| `refl`が数え上げで`x ≤ y`を証明する | 積ごとの係数の比較から、実際の順序が出る | 証明済み（`atMost_le`） |
| 証明の和`h + k`、積`h * k`、倍`n * h`、数え上げによる帰結 | どれも自然数について正しい | 証明済み（`Proves.sound`） |
| 反証：`x ≤ y`を満たす数がなければ、何でも出る | kernelが反証と認めた順序は、本当に成り立たない | 証明済み（`refuted_sound`） |
| `elim`は、正規形の最後の数の分だけ進む | 進めた結果が、帰納法の値と一致する | 証明済み（`recur_value`） |
| 順序の証明は、どれも変換で等しい | モデルで、順序が高々1点の集合になる | F1集合モデルで証明済み（`F1/Sound.lean`） |
| 動かない側面の箱は、数と列挙型では元の値になる | モデルで、これらの型のpathがすべて一定である | F1集合モデルで証明済み（`F1/Sound.lean`） |
| `type u`、`u32`、`bool`、`nat`、引数のない和型の上のtransportは何もしない | 同上 | F1集合モデルで証明済み（`F1/Sound.lean`） |

**証明済みの範囲について。** 証明したのは、Leanで書き直した規則についてです。kernelのコードについて
ではありません。違いは3つあります。

- kernelには同じ結果を速く出す道（積の索引、詰めた指数、線形な和の特別扱い）があり、それは
  含みません。段階2の後は、Lean側の検査器が単純な道で調べ直すので、速い道の正しさは要りません。
- 数の中に現れる「数でない項」どうしの比較が正しいことは、仮定にしています（`Respects`）。
  これは変換全体の健全性で、モデルを作るときに示します。
- 正しさ（受理したものは正しい）だけで、完全性（正しいものは受理する）は示していません。
  `probes/numbers/`のプログラムが、規則とkernelの判定が実際に一致することを例で確かめます。

## 7. Kubusについて

### 7.1 どういうものか

Lean 4で書かれたcubical型理論の証明支援系です。CCHM流の理論（De Morganの区間、`transp`と
`hcomp`、Glue、宇宙、高階の和型）を、規則の定義、導出を返す検査器、集合論の中のcubical setsの
モデルの3つで構成しています。主張は次の3つです。

- **検査器の健全性:** 検査器が受理した宣言の列には、規則による導出がある。
- **無矛盾性:** 整った宣言の列の上で、`(A : U₀) → A`の閉じた項はない。
- **canonicity:** 引数のない和型の閉じた項は、標準形に等しい。

### 7.2 確かめたことと、まだのこと

対象は`3e301e1`（2026-10-15）です。

| 項目 | 結果 |
|---|---|
| 規則が従う論文 | CCHMと、Coquand–Huber–Mörtbergの高階の和型。Lyrenと同じ |
| 規模 | 規則、検査器、メタ理論が約2.3万行。モデルが約9.6万行 |
| `sorry`や独自の公理 | ソースを検索した範囲では、コメント1か所のほかに見つからない |
| 検査器とメタ理論のビルド | 手元で成功（Lean 4.30.0） |
| モデルのビルドと公理の検査 | このrepoのCI（`audit`）で成功（[2026-12-29の実行](https://github.com/wogikaze/lyren-soundness/actions/runs/52548442642)、約19分）。`Model.consistent0`、`Model.kernel_consistent0`、`Model.Whnf.canonicity`は、`propext`、`Classical.choice`、`Quot.sound`だけに依存する |
| 定理の文の読解 | 読んだ。結果はこの表の下 |
| 実績 | 2026年10月の数日間に、botの名義で公開された。査読や、他の利用例は見つけていない |
| ライセンス | MIT |

実績が乏しいので、「Leanが通した」ことと「定理が意図した内容である」ことを分けて確かめます。
前者はCIで、後者は段階4で人が読みます。

**定理の文を読んだ結果。** 読んだのは、Kubusの`docs/metatheory.md`が「これだけ読めば信じられる」と
挙げるものです。

| ファイル | 読んだ範囲 |
|---|---|
| `KubusCore/Syntax.lean` | 全部。区間と面、項、代入、規則が使う演算（`comp`、`transpGlueWith`、`hcompU`など）、和型の宣言 |
| `KubusCore/Meta/Minimal.lean` | 全部。規則（`Wf0`、`HasTy0`、`EqTm0`）、宣言の検査（`DataDecl.Wf0`、`WfSig0`）、`Consistent0` |
| `KubusCore/Rules.lean` | 構造規則、和型の規則、末尾の定義（文脈、`truncate`、`WfSig`、`Consistent`） |
| `KubusCore/Boundary.lean`、`KubusCore/Meta/Defs.lean` | 全部 |
| `model/Model/Minimal.lean`、`model/Model/Canon/Statement.lean` | 全部。定理の文と`Canon` |
| `KubusCore/Kernel/Main.lean` | `checkSig`の型と`checkSig_sound`だけ |

読んでいないのは、検査器の中身、メタ理論とモデルの証明です。これらはLeanが検査します。
`transpPi`や`transpGlueWith`などの演算が、論文の式と一字ずつ合うかも確かめていません。無矛盾性には
要りませんが（モデルは、書かれた規則をそのまま正当化します）、「Lyrenと同じ理論か」には関わります。
これは段階1の対応表で確かめます。

気づいた点は次のとおりです。

- **文は意図どおりで、空虚ではない。** `Consistent0`は「整った宣言の列`S`の上で、変数も次元も面の
  制限もない文脈では、どの項も`(A : U₀) → A`の型を持たない」です。仮定の`WfSig0 S`は空の列で
  成り立ち、検査器は自然数や円の宣言を受理します（Kubusの`tests/kernel`）。型`(A : U₀) → A`自身は
  規則で型になります。
- **`kernel_consistent0`の仮定は`checkSig S = .ok h`である。** これを使うには`checkSig`を実行する
  必要があります。コンパイルして実行すれば、Leanの処理系を信じることになります
  （[10節](#10-証明しても残る仮定)の「実行環境」）。
- **文に現れる制限は、[7.3](#73-lyrenとの差)の表と合う。** levelは`maxLevel = 4`まで。和型の引数は
  「和型を含まない型」か「同じ引数での和型自身」だけ。添字はない。構成子の境界は、引数と前の
  構成子だけで書く。
- **引数のない和型の上のtransportが何もしないことは、Kubusの規則にもある**（`transpData0`）。
  [6節](#6-lyren独自の規則)の最後の行のうち、和型の分はKubusのモデルが既に正当化しています。
- **Glueのtransportを、Kubusは止めずに計算する。** `transp`の前提は「線が面の上で一定」だけで、
  `transpGlueWith`は中の型を`unglue`した側面つきの`comp`で運びます。#6912でLyrenに示した2つの
  直し方のうち、1つ目にあたります。
- **canonicityの文は、引数のない和型の閉じた項だけについてである。** 構成子の、和型でない引数は
  任意の閉じた項のままです。段階7の`nat`と`bool`には足ります。


### 7.3 Lyrenとの差

**Lyrenにあり、Kubusにないもの。** これらは理論に足し、モデルで正当化する必要があります。

| もの | 難しさの見込み | 備考 |
|---|---|---|
| `refl`で計算する恒等型 | 中 | Lyrenの`x = y`は「一定だと分かっている面」を持つpath。CCHM 9.1節の恒等型として知られている |
| 上限のないlevelと、levelについて一般の宣言 | 中 | Kubusのlevelは4段まで。Leanでは無限個の宇宙を一つの定理で扱えないため |
| 添字付きの族 | 中 | 添字を恒等型の入力に直せる見込み |
| 互いに再帰する和型の組 | 中 | タグ付きの一つの和型に直せる見込み |
| 関数を通る再帰`∀ (z : e) -> t` | 中 | Kubusは有限個の再帰引数だけ。「後で足せる」としている |
| 引数に族を取る和型 | 中 | Kubusの引数は小さい型か宇宙に限られる |
| 数の正規形と、順序の型 | 小〜中 | [6節](#6-lyren独自の規則)の補題をモデルに移す |
| 端に関数の値を持つpathの構成子 | 中〜大 | Kubusの境界は「単純な」形に限られる |
| `flat`（2次元の構成子） | 大 | 先例が最も少ない |

**Kubusにあり、Lyrenにないもの。** Lyrenのほうが厳しいだけなので、健全性の障害にはなりません。

| もの | 備考 |
|---|---|
| 宇宙の累積（`A : U_l`なら`A : U_(l+1)`） | Lyrenは累積なし |
| pathのeta | Lyrenでは、変数のpathは`\| i -> p i`と変換で等しくない |
| 面の上だけでの側面の比較 | Lyrenは、面が成り立たない場所でも側面を比べる |

### 7.4 使い方

今は、版を固定した依存として使っています。規則を足す段階（段階1）で、`KubusCore`と`model`を
MITライセンスの表示と一緒にこのrepoへ写します。写した後は、元のKubusの更新を自動では
取り込みません。

## 8. Lyrenの版の扱い

Lyrenのmainは数分おきに動きます。古い版で確かめた結果は、すぐに意味を失います。

- **実行して確かめるときは、常に最新のmainを使う。** `tools/probe.sh`は、専用のclone（`.lyren/`）を
  毎回`origin/main`に進め、版が変わっていればbootしてから走ります。使った版を最初に表示します。
- **パッチや修正を試すときだけ、`lyr`を指定する。** `tools/probe.sh --lyr PATH`は、自分で作った
  `lyr`で同じ検査を走らせます。この場合は「mainとは限らない」と表示します。
- **読んだ結果には版を書く。** コードや仕様を読んで分かったことは、読んだ版と一緒に記録します。

Leanの規則集は、Lyrenの仕様のある版に対応します。mainが規則を変えたら、`probes/`の判定が
変わることで気づけるようにします。完全に追従させる運用は段階6です。

## 9. 規模と危険

**規模の目安。** Kubusのモデルは約9.6万行、メタ理論は約1.7万行です。Lyrenとの差を足す仕事も、
それに近い桁になりえます。F1だけなら、ずっと小さいはずです。どちらも、まだ測った数字では
ありません。

| 危険 | 影響 | 対処 |
|---|---|---|
| Kubusの定理が、意図より弱い内容だった | 段階5の土台がなくなる | 段階4で文を読む。F1の定理はKubusに依存しない形で取る |
| Lyrenとの差が大きく、Kubusのモデルを大きく書き直すことになる | 段階5が重くなる | 段階5の順番を難しさの低い順にし、できた所までを定理として出す |
| 段階3の「集合のモデルで足りる」仮説が外れる | F1を狭める | 次元を外した範囲に切り替える |
| Lyrenの規則が先に変わっていく | 証明が古くなる | `probes/`で気づく。段階6で運用にする |
| 規則の誤りが見つかる | Lyren側の修正が要る | 最小のプログラムと一緒に報告する。これは成果でもある |
| 書き出しの追加について、合意が得られない | 段階2がLyrenの外に残る | 手元のパッチ（`recheck/export.patch`）で続ける。kernelのファイルを変えない追加なので、mainが動いても当たりやすい。当たらなくなればCIで気づく |

## 10. 証明しても残る仮定

目標の定理が完成しても、次のものは信じることになります。

- **Leanのkernel**と、3つの標準公理（`propext`、`Classical.choice`、`Quot.sound`）。levelの扱いに
  よっては、大きな集合の存在も加わります。
- **規則集が、意図した理論を書いていること。** 人が読んで確かめるしかありません。そのために、
  信じる部分（項、規則、定理の文）を小さく、読みやすく保ちます。
- **T3。** elaboratorがソースを別の主張に読み替えた場合、その別の主張が正しく証明されるだけです。
  `trusted.md`の「What the kernel cannot see」と同じ限界です。
- **実行環境。** Leanの検査器をコンパイルして動かす処理系と、ハードウェア。
- **Tono。** kernelを通した証明は守られますが、`lyr check`が使う2回の再生は対象外です。

## 11. 決めたことと、残る問い

| 問い | 答え |
|---|---|
| 証明の言語 | Lean 4 |
| 証明の場所 | Lyrenの外の、このrepo |
| cubicalの土台 | Kubus |
| Lyrenの版 | 実行は常に最新のmain。パッチを試すときだけ`lyr`を指定する |
| levelの上限 | **未定。** 推奨は、まず固定の段数で証明し、超えたunitは検査器が拒否する |
| 最初に公表する主張 | **未定。** 推奨はF1だけ。「`ua`と高階の和型を含まないunitについて」と明記する |
| Lyren側の書き出し（段階2） | **提案中（[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)）。** 手元では`recheck/export.patch`＋`recheck/assemble.py`で単一・多モジュールともに動作。`lyren export 1`の設計案を[docs/export-v1-proposal.md](export-v1-proposal.md)にまとめ、Lyren側と相談中 |
| Glueのtransportの計算規則（段階0） | **確定。** Lyren `8449cd2fa9`（Refs [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912)）が「中の型が面上で動くときはtransportを止める」方式で修正済み |
| このrepoのライセンス | **未定。** Kubusを写す時点で、MITの表示が必要になる |

関係するLyrenのissueは、#12（独立な検査器）、#68（cubicalなkernel）、#4411（kernelの現状）です。

## 12. 次の一歩

1. **[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)（v1 書き出し形式）と [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)（`derive_projection`）の返答を受ける。** 合意が取れ次第、`lyren export 1`の実装・PRへ進む。
2. **段階5（F2）の残差統合。** `LyrenSoundness/F2/`＋`audit/Audit/F2Sound.lean`でKubus上のF2コア（`ua`/Glue/`hcompU`・1D/2D HIT・`Nat`/`Bool`/`Le`・`1 ≤ 0`）を証明済み。残るLyren固有規則（多項式正規形算術・厳密`Id`・`flat`のパス引数構成子・添字付き／相互再帰和型）をKubusモデル本体へ直接拡張し、`recheck --f2`のカバレッジを広げる。
3. **段階6（Lyren側CIでの必須化）・段階7（正規化、usage消去）。** 台帳（[docs/ledger.md](ledger.md)）とF2の`Bool`/`Nat` canonicityは完了済み。

## 13. 出典

論文は要旨と検索結果で確認し、本文は読んでいません。Kubusは文書とコードの一部を読みました。

| 文献 | ここでの役割 |
|---|---|
| Cohen, Coquand, Huber, Mörtberg, [Cubical Type Theory](https://arxiv.org/abs/1611.02108)（CCHM） | Lyrenが従う規則 |
| Coquand, Huber, Mörtberg, [On Higher Inductive Types in Cubical Type Theory](https://arxiv.org/abs/1802.01170) | transportとcompositionの分け方、高階の和型 |
| [Kubus](https://github.com/mitschabaude-bot/kubus)の`docs/metatheory.md`、`model/README.md`、`model/PROOF.md` | 土台。規則の誤りの記録 |
| Orton, Pitts, [Axioms for Modelling Cubical Type Theory in a Topos](https://arxiv.org/abs/1712.04864) | モデルの公理的な作り方 |
| Licata, Orton, Pitts, Spitters, [Internal Universes in Models of Homotopy Type Theory](https://arxiv.org/abs/1801.07664) | 宇宙の作り方 |
| Huber, [Canonicity for Cubical Type Theory](https://arxiv.org/abs/1607.04156) | canonicity |
| Coquand, Huber, Sattler, [Canonicity and homotopy canonicity for cubical type theory](https://arxiv.org/abs/1902.06572) | 同上 |
| Sterling, Angiuli, [Normalization for Cubical Type Theory](https://arxiv.org/abs/2101.11479) | Cartesianな理論の正規化 |
| Adjedj ほか, [Martin-Löf à la Coq](https://arxiv.org/abs/2310.06376) | cubicalでない型理論の、証明付き検査器 |
| Sozeau ほか, [MetaCoq](https://github.com/MetaCoq/metacoq) | 実用の検査器の検証。正規化を仮定に置く例 |
| Carneiro, [Lean4Lean](https://arxiv.org/abs/2403.14064) | 実用のkernelを後から検証する例。証明はまだ一部 |
| Abel, Danielsson, Eriksson, [A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized](https://doi.org/10.1145/3607862) | usageと消去 |
