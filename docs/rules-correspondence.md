# Stage 1: Kernel Rules Correspondence Table

Complete 1-to-1 correspondence between every typing branch (`verify_chain`, `derive_step`),
every conversion branch (`convertible`), and every Kan computation branch (`moved_at`,
`composed_at`) in Lyren's dependent kernel (`.lyren/lyren/compiler/dependent/`, audited at
Lyren `60b33e1075`) and the Lean formalizations in this repository:

- **F1**: [LyrenSoundness/F1/Rules.lean](../LyrenSoundness/F1/Rules.lean) + [LyrenSoundness/Numbers/](../LyrenSoundness/Numbers/) (Mathlib-free ZF set model + verified checker `F1.checkUnit`)
- **F2**: [LyrenSoundness/F2/Core.lean](../LyrenSoundness/F2/Core.lean) + `KubusCore/Rules.lean` (Kubus cubical sets model in [audit/Audit/F2Sound.lean](../audit/Audit/F2Sound.lean) + verified checker `F2.checkUnit`)
- **`recheck`**: [recheck/Recheck/Check.lean](../recheck/Recheck/Check.lean) + [Value.lean](../recheck/Recheck/Value.lean) (unverified independent second checker, plus `--f1` and `--f2` bridges)

This fulfills Stage 1's completion condition in [roadmap.md](roadmap.md#段階1-規則を一つの定義にまとめる):
> `derive_step` の全分岐と、変換の全規則に、対応する規則か「範囲外」の印がある。

---

## 1. Top-Level Declarations (`kernel.lyr:50–125`, `verify_chain` & `verify_entry`)

| Lyren tag / branch | Kernel source | F1 (`F1/Rules.lean`) | F2 (`F2/Core.lean` / `KubusCore`) | `recheck` | Status / Notes |
| --- | --- | --- | --- | --- | --- |
| `31` ordinary definition (`19` entry, non-level, single clause) | `kernel.lyr:58, 96` | `WfUnit.defDecl` (`opaque := false`) | `WfSig` (`.defn body ty`) | `Check.lean` (`verifyDef`) | **Covered (F1 & F2)** |
| `31` level definition (`claim = 4`) | `kernel.lyr:101` | Out of F1 (levels fixed `≤ 4`) | Out of F2 (`maxLevel = 4`) | `Check.lean` (`verifyRank`) | **Out of F1/F2** (checked by `recheck`) |
| `31` two-clause overloaded definition (`claim = 29`, `value = 28`) | `kernel.lyr:102–108` | Out of F1 (disjoint arms `u32`/`bool`) | Out of F2 | `Check.lean` (`verifyOverload`) | **Out of F1/F2** (erasure/overload sugar; checked by `recheck`) |
| `32` saved elaborator call replay | `kernel.lyr:63–66` | Intentionally forgotten (soundness-neutral) | Intentionally forgotten | Counted, not replayed | **Forgotten (soundness-neutral)** — see `roadmap.md` Stage 2 |
| `49` sum / HIT declaration | `kernel.lyr:68–71`, `kernel_sums.lyr` | `WfUnit.dataDecl` (parameterized, non-indexed, non-mutual, 0D) | `WfSig` (`.data DataDecl`, parameterized, 1D/2D HITs); indexed/mutual/quotient+`flat` proved in `audit/Audit/F2Model/{IndexedMutual,HigherHIT}.lean` | `Check.lean` (`verifySum`, mutual/indexed/HO, 0D) | **Covered (F1: 0D; F2: 1D/2D HITs; `Model.Fib` semantics proved for indexed/mutual/quotient/`flat`)**; syntax wiring into `KubusCore.Kernel` remains |
| `67` opaque definition (`first ≠ 0`) | `kernel.lyr:73–79` | `WfUnit.defDecl` (`opaque := true`, no delta) | `WfSig` (`.defn`, unfolded only by Kubus; forgetting opacity only increases conversions) | `Check.lean` (`verifyOpaque`) | **Covered (F1 & F2)** — forgetting opacity preserves derivations |
| `67` trusted assumption (`first = 0`, `trust.authorized`) | `kernel.lyr:76` | **Rejected** (no axioms allowed) | **Rejected** | **Rejected** (`rejected_opaque_without_body.rec`) | **Intentionally rejected** — soundness assumes no unproven axioms |
| `verify_schema` (`17` leading level binders) | `kernel.lyr:132, 149–162` | Monomorphized at concrete levels `≤ 4` in `F1Bridge` | Monomorphized at concrete levels `≤ 4` in `F2Bridge` | `Check.lean` (full schema) | **Monomorphized in bridges**; unbounded universe polymorphism remains out of single-model F1/F2 |

---

## 2. Typing Rules (`kernel.lyr:191–248`, `derive_step`)

Every single match arm of `derive_step` in `kernel.lyr:192–245`:

| Tag | Construct | Kernel source | F1 (`F1/Rules.lean`) | F2 (`KubusCore/Rules.lean` / `F2/Core.lean`) | `recheck` | Status / Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `1` | Variable (`assumption`) | `kernel.lyr:194–200` | `HasTy.var` | `HasTy.var` | `Check.lean` | **Covered (F1 & F2)** |
| `2` (`y = 34`) | `nat` numeral | `kernel.lyr:202` | `HasTy.natLit` | `F2.natLit` (`HasTy.con` on `natIdx`) | `Check.lean` | **Covered (F1 & F2)** |
| `2` (`fits_word`) | `u32` numeral | `kernel.lyr:203` | `HasTy.u32Lit` | `F2.u32Lit` (`HasTy.con` on `u32Idx`) | `Check.lean` | **Covered (F1 & F2)** |
| `3` | Universe `type l` | `kernel.lyr:204–207` | `HasTy.univ` (`l ≤ 4`) | `HasTy.univ` (`l ≤ maxLevel = 4`) | `Check.lean` | **Covered (F1 & F2 up to `maxLevel = 4`)** |
| `5, 6, 34` | Primitive types `u32`, `bool`, `nat` | `kernel.lyr:208` | `HasTy.u32`, `.bool`, `.nat` | `U32Ty`, `BoolTy`, `NatTy` (`HasTy.data`) | `Check.lean` | **Covered (F1 & F2)** |
| `35` | `usage` type | `kernel.lyr:208` | Opaque `Usage : U₀` in `F1Bridge` (usage annotations forgotten) | Forgotten / out of F2 (restricts acceptance only) | `Check.lean` | **Forgotten (soundness-neutral)**; `F1Bridge` translates `usage` |
| `7, 8` | `true`, `false` | `kernel.lyr:209–210` | `HasTy.btrue`, `.bfalse` | `F2.btrue`, `F2.bfalse` | `Check.lean` | **Covered (F1 & F2)** |
| `10` | Application (`derive_shared` / `derive_spine`) | `kernel.lyr:211, 311–374` | `HasTy.app` | `HasTy.app` | `Check.lean` | **Covered (F1 & F2)** |
| `11` | Dependent function type `Π` (`derive_binder`) | `kernel.lyr:212, 375–392` | `HasTy.pi` | `HasTy.pi` | `Check.lean` | **Covered (F1 & F2)** |
| `11` (`z = 94`) | Effect-row function type `A → B / row` | `kernel.lyr:375`, `rows.lyr` | Out of F1 (restricts acceptance only) | Out of F2 (restricts acceptance only) | `Check.lean` | **Forgotten (soundness-neutral)** — no term introduces an effect in dependent code |
| `46` | Dependent pair type `Σ` (`derive_binder`) | `kernel.lyr:213, 375–392` | `HasTy.sigma` | `HasTy.sigma` | `Check.lean` | **Covered (F1 & F2)**; pair labels forgotten (restrict acceptance only) |
| `12` | Lambda abstraction `λ` + `verify_usage` | `kernel.lyr:214–219` | `HasTy.lam` (usage forgotten) | `HasTy.lam` (usage forgotten) | `Check.lean` | **Covered (F1 & F2)**; usage check forgotten (soundness-neutral) |
| `36` (`z = 0`) | `refl a` | `kernel.lyr:220`, `kernel_paths.lyr` | `HasTy.idRefl` / `HasTy.plam` | `HasTy.plam` (`plam a.dshift`) | `Check.lean` | **Covered (F1 & F2)** |
| `36` (`z ≠ 0`) | Path / `PathP` type `x = y` | `kernel.lyr:220`, `kernel_paths.lyr` | `HasTy.id` / `HasTy.pathP` | `HasTy.path` | `Check.lean` | **Covered (F1 & F2)** |
| `39` | Path elimination `elim` (`pelim` / `J`) | `kernel.lyr:221`, `kernel_paths.lyr` | `HasTy.idElim` (strict on `refl`) | CCHM `HasTy.transp` in `F2Bridge`; strict `refl`-computing `Id` & `idElimV_refl` proved in `audit/Audit/F2Model/StrictId.lean` | `Check.lean` | **Covered in F1 & `Audit.F2Model.StrictId` (`Model.Fib`)**; syntax wiring into `KubusCore.Kernel` remains |
| `64` | Path lambda `\| i -> t` (with constant face) | `kernel.lyr:222`, `kernel_paths.lyr` | `HasTy.plam` | `HasTy.plam` | `Check.lean` | **Covered (F1 & F2)** |
| `65` | Path application `p r` | `kernel.lyr:223`, `kernel_paths.lyr` | `HasTy.papp` | `HasTy.papp` | `Check.lean` | **Covered (F1 & F2)** |
| `76` | Transport (`derive_transport`) | `kernel.lyr:224`, `kernel_paths.lyr` | `HasTy.transp` | `HasTy.transp` | `Check.lean` | **Covered (F1 & F2)** |
| `77` | Composition `hcomp` (`derive_composition`) | `kernel.lyr:225`, `kernel_paths.lyr` | `HasTy.hcomp` | `HasTy.hcomp` | `Check.lean` | **Covered (F1 & F2)** |
| `84` | Glued type `Glue` (`derive_glued`) | `kernel.lyr:226`, `kernel_glue.lyr` | Out of F1 (by definition) | `HasTy.glue` | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `86` | Glued element `glue` (`derive_element`) | `kernel.lyr:227`, `kernel_glue.lyr` | Out of F1 | `HasTy.glueEl` | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `87` | Unglue (`derive_unglued`) | `kernel.lyr:228`, `kernel_glue.lyr` | Out of F1 | `HasTy.unglue` | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `47` | Pair `(a, b)` (`derive_pair`) | `kernel.lyr:229, 446–460` | `HasTy.pair` | `HasTy.pair` | `Check.lean` | **Covered (F1 & F2)** |
| `48` | Projection `p.0`, `p.1` (`derive_projection`) | `kernel.lyr:230, 462–469` | `HasTy.fst`, `HasTy.snd` | `HasTy.fst`, `HasTy.snd` | `Check.lean` | **Covered (F1 & F2)**; Lyren missing `< 2` guard reported in [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585) |
| `49` | Sum type constant | `kernel.lyr:232` | `HasTy.data` | `HasTy.data` | `Check.lean` | **Covered (F1 & F2)** |
| `67` | Opaque constant (verified mark `= 1`) | `kernel.lyr:235` | `HasTy.const` | `HasTy.const` | `Check.lean` | **Covered (F1 & F2)** |
| `50` | Sum constructor (`derive_constructor`) | `kernel.lyr:236`, `kernel_sums.lyr` | `HasTy.ctor` | `HasTy.con` | `Check.lean` | **Covered (F1: 0D; F2: 0D/1D/2D HITs)** |
| `51` | Sum induction (`derive_induction`) | `kernel.lyr:237`, `kernel_sums.lyr` | `HasTy.dataElim` | `HasTy.elim` | `Check.lean` | **Covered (F1 & F2)**; mutual/indexed/HO sums out of F1/F2 |
| `68, 69` | `nat` sum-of-products / product (`derive_number`) | `kernel.lyr:238–239, 250–266` | `HasTy.natAdd`, `HasTy.natMul` | `F2.addIdx`, `F2.mulIdx` (`Nat` elim) | `Check.lean` | **Covered (F1: primitive NF; F2: defined `Nat` ops)** |
| `70` | Order type `x ≤ y` (`derive_order`) | `kernel.lyr:240`, `arithmetic.lyr` | `HasTy.le` | `F2.leApp` (`leIdx`) | `Check.lean` | **Covered (F1: primitive; F2: defined `le`)** |
| `71` | Natural number induction (`derive_recursion`) | `kernel.lyr:241`, `arithmetic.lyr` | `HasTy.natElim` | `HasTy.elim` on `natIdx` (`F2Bridge`) | `Check.lean` | **Covered (F1 & F2)**; `recur` last-numeral step proved in `F1` & `Numbers/Induction.lean` |
| `79` | Boolean induction (`derive_cases`) | `kernel.lyr:242`, `kernel_sums.lyr` | `HasTy.boolElim` | `HasTy.elim` on `boolIdx` | `Check.lean` | **Covered (F1 & F2)** |
| `72` | Order proof by counting (`derive_bound`) | `kernel.lyr:243`, `arithmetic.lyr` | `HasTy.leRefl`, `HasTy.leBound` | Closed soundness in `F2/NumbersBridge`; open NF rules in F1 | `Check.lean` | **Covered in F1 & `Numbers/Orders.lean`**; open NF order proofs out of Kubus model |
| `73` | Sum of order proofs (`derive_joint`) | `kernel.lyr:244`, `arithmetic.lyr` | `HasTy.leAdd` | Same as `72` | `Check.lean` | **Covered in F1 & `Numbers/Orders.lean`** |
| `74` | Product / scaling of order proofs (`derive_scaled`) | `kernel.lyr:245`, `arithmetic.lyr` | `HasTy.leMul`, `HasTy.leScale` | Same as `72` | `Check.lean` | **Covered in F1 & `Numbers/Orders.lean`** |
| `75` | Refutation of impossible order (`derive_refuted`) | `kernel.lyr:246`, `arithmetic.lyr` | `HasTy.leRefute` | Closed `le 1 0 ≡ Empty` + `refuted_sound` in `F2` | `Check.lean` | **Covered in F1 & `Numbers/Orders.lean`**; open NF refutation out of Kubus model |
| `_` | Any other tag | `kernel.lyr:247` | Rejected | Rejected | Rejected | **Covered** |

---

## 3. Conversion & Eta Rules (`substitution.lyr:493–658`, `convertible`)

| Branch in `convertible` | Source | F1 (`F1/Rules.lean`) | F2 (`KubusCore/Rules.lean`) | `recheck` | Status |
| --- | --- | --- | --- | --- | --- |
| Reflexivity (`x = y`), congruence of all term constructors | `substitution.lyr:496, 502–540` | `EqTm.refl`, `.symm`, `.trans`, congruence rules | `EqTm.refl`, `.symm`, `.trans`, congruence rules | `Value.lean` (`same`) | **Covered (F1 & F2)** |
| β-reduction (`apply`, `project`, `eliminate`, `cases`, `natrec`) | `substitution.lyr:237, 342, 350`, `numbers.lyr:222` | `EqTm.piBeta`, `.fstBeta`, `.sndBeta`, `.boolBeta*`, `.natBeta*`, `.natRecur`, `.dataBeta`, `.idBeta` | `EqTm.piBeta`, `.fstBeta`, `.sndBeta`, `.elimCon`, `.elimHcomp` | `Value.lean` | **Covered (F1 & F2)** (`idBeta`/`natRecur` strict in F1) |
| Function η (`tag 12`, `same_at_input`) | `substitution.lyr:541–542` | `EqTm.piEta` | `EqTm.piEta` | `Value.lean` | **Covered (F1 & F2)** |
| Pair η (`tag 47`, `same_components`) | `substitution.lyr:543–544` | `EqTm.sigmaEta` | `EqTm.sigmaEta` | `Value.lean` | **Covered (F1 & F2)** |
| Order proof irrelevance (`tag 72`, `same_proof`) | `substitution.lyr:528, 545–546, 559` | `EqTm.leIrr` | Proved in `audit/Audit/F2Model/Discrete.lean` (`fib_leSemC`, `leSem_irr`); closed `le` in `F2/NumbersBridge.lean` | `Value.lean` | **Covered (F1 & `Audit.F2Model.Discrete`)**; syntax wiring into `KubusCore.Kernel` remains |
| Arithmetic normal-form equality (`68` `same_number`, `69` `same_product`) | `substitution.lyr:521–522`, `arithmetic.lyr` | `EqTm.natNorm` (`Numbers.sameNumber`) | Proved in `audit/Audit/F2Model/Discrete.lean` (`natSem_sameNumber_eq`, `natRecSem_recur`) | `Value.lean` (`Normal.lean`) | **Covered (F1 & `Audit.F2Model.Discrete`)**; syntax wiring into `KubusCore.Kernel` remains |
| Path application at `0`/`1`, `plam` beta | `substitution.lyr:532`, `paths.lyr` | `EqTm.pappBeta`, `.pappZero`, `.pappOne` | `EqTm.pappBeta`, `.papp0`, `.papp1`, `.peta` | `Value.lean` | **Covered (F1 & F2)** |
| `Glue` face reduction, `glue`/`unglue` beta & eta (`84, 86, 87`) | `substitution.lyr:536–539, 547–548`, `glue.lyr` | Out of F1 | `EqTm.glueFace`, `.glueElFace`, `.unglueFace`, `.glueBeta`, `.glueEta` | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `same_row` (`94`), `same_labels`, `same_level` (`15, 16`) | `substitution.lyr:505–507, 540, 549, 565, 654` | Labels/rows forgotten; concrete levels `≤ 4` | Labels/rows forgotten; concrete levels `≤ 4` | `Value.lean` | **Forgotten / concrete (soundness-neutral)** |

---

## 4. Kan Computation Rules (`transport.lyr:44–155` & `composition.lyr:30–140`)

| Operation & Type | Kernel source | F1 (`F1/Rules.lean`) | F2 (`KubusCore/Rules.lean`) | `recheck` | Status |
| --- | --- | --- | --- | --- | --- |
| `transp` on full face (`φ = 1`) | `transport.lyr:49` | `EqTm.transpFace` | `EqTm.transpFace` | `Value.lean` | **Covered (F1 & F2)** |
| `transp` on `U`, `u32`, `bool`, `nat`, parameterless 0D sum | `transport.lyr:62, 68–70` | `EqTm.transpUniv`, `.transpU32`, `.transpBool`, `.transpNat`, `.transpData0` | `EqTm.transpUniv`, `.transpData0` (covers `Bool`, `Nat`, `U32`, `Empty`, `Unit`) | `Value.lean` | **Covered (F1 & F2)** |
| `transp` on `Π` (`moved_function`) | `transport.lyr:64, 79–90` | `EqTm.transpPi` | `EqTm.transpPi` | `Value.lean` | **Covered (F1 & F2)** (Lyren's `may_not_choose` usage guard only reduces computation) |
| `transp` on `Σ` (`moved_pair`) | `transport.lyr:65, 118` | `EqTm.transpSigma` | `EqTm.transpSigma` | `Value.lean` | **Covered (F1 & F2)** |
| `transp` on `Path` (`moved_path`) | `transport.lyr:67, 128` | `EqTm.transpPath` | `EqTm.transpPath` | `Value.lean` | **Covered (F1 & F2)** |
| `transp` on `Glue` (`moved_glued`) | `transport.lyr:66`, `glue.lyr` | Out of F1 | `EqTm.transpGlue` (Kubus `transpGlueWith`; Lyren `#6912` fixed in `8449cd2fa9` by staying neutral when base moves on face) | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `transp` on parameterized constructor (`moved_element`) | `transport.lyr:72, 146` | Out of F1 (`transpData0` only) | `EqTm.transpCon` | `Value.lean` | **Covered (F2)** |
| `hcomp` on full side (`φ = 1`) | `composition.lyr:35` | `EqTm.hcompFace` | `EqTm.hcompFace` | `Value.lean` | **Covered (F1 & F2)** |
| `hcomp` on `U` (`hcompU` → `Glue`) | `composition.lyr:55` | Out of F1 | `EqTm.hcompU` (`Tm.hcompU` → `Glue`) | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `hcomp` on `Π`, `Σ`, `Path` | `composition.lyr:57–58, 61–63` | `EqTm.hcompPi`, `.hcompSigma`, `.hcompPath` | `EqTm.hcompPi`, `.hcompSigma`, `.hcompPath` | `Value.lean` | **Covered (F1 & F2)** |
| `hcomp` on `Glue` (`composed_glued`) | `composition.lyr:60`, `glue.lyr` | Out of F1 | `EqTm.hcompGlue` | `unsupported` (`--f2` verifies) | **Covered (F2)** |
| `hcomp` on `x ≤ y`, primitive types (constant tube), 0D enum (empty tube) | `composition.lyr:59, 64–66, 75–77` | `EqTm.hcompLe`, `.hcompPrim`, `.hcompEnum` | Proved in `audit/Audit/F2Model/Discrete.lean` (`discrete_tube_const`, `fib_discreteC`) | `Value.lean` | **Covered (F1 & `Audit.F2Model.Discrete`)**; syntax wiring into `KubusCore.Kernel` remains |
| `hcomp` on matching constructors with inputs (`composed_element`) | `composition.lyr:74, 257` | Out of F1 | `EqTm.hcompCon` | `unsupported` | **Covered (F2)** |
| `hcomp` on HIT (`is_higher`) | `composition.lyr:73` | Out of F1 | Neutral formal `hcomp` (eliminated by `EqTm.elimHcomp`) | `unsupported` (`--f2` verifies) | **Covered (F2)** |
