import KubusCore.Meta.Cof

/-!
# The F1 core fragment: functions, pairs, universes, paths

The typing and equality rules of `KubusCore.Meta.Minimal` restricted to functions (`Π`),
pairs (`Σ`), universes (`U_l`, `l ≤ maxLevel`), paths (`PathP`, `(i : I) → A`), systems
(`split`, `abort`), and Kan operations (`transp`, `hcomp`), without `Glue`, `hcompU`,
or inductive types.

This is the Stage 3.1 testbed for checking the set-model hypothesis of the roadmap in Lean:
interval variables take values in `{0, a, 1}`, values are plain sets independent of stage,
and every derivable term is invariant under specializing `a` to `0` or `1`.
-/

namespace LyrenSoundness.SetModel

open KubusCore KubusCore.Tm

mutual

/-- Context well-formedness in the core fragment (no signature needed). -/
inductive Wf : Nat → I → Ctx → Prop
  | nil {Ψ Φ} : Φ.Scoped Ψ → Wf Ψ Φ []
  | cons {Ψ Φ Γ A l} : HasTy Ψ Φ Γ A (univ l) → Wf Ψ Φ (A :: Γ)

/-- Typing judgments in the core fragment. -/
inductive HasTy : Nat → I → Ctx → Tm → Tm → Prop
  /- structural -/
  | var {Ψ Φ Γ x A} : Wf Ψ Φ Γ → Γ.lookup x = some A → HasTy Ψ Φ Γ (var x) A
  | conv {Ψ Φ Γ t A B l} : HasTy Ψ Φ Γ t A → EqTm Ψ Φ Γ A B (univ l) → HasTy Ψ Φ Γ t B
  | restrict {Ψ Φ Φ' Γ t A} : Φ'.Scoped Ψ → I.Entails Φ' Φ → HasTy Ψ Φ Γ t A → HasTy Ψ Φ' Γ t A
  | univ {Ψ Φ Γ l} : l + 1 ≤ maxLevel → Wf Ψ Φ Γ → HasTy Ψ Φ Γ (univ l) (univ (l + 1))
  | cumul {Ψ Φ Γ A l} : l + 1 ≤ maxLevel → HasTy Ψ Φ Γ A (univ l) → HasTy Ψ Φ Γ A (univ (l + 1))
  /- Π -/
  | pi {Ψ Φ Γ A B l} : HasTy Ψ Φ Γ A (univ l) → HasTy Ψ Φ (A :: Γ) B (univ l) →
      HasTy Ψ Φ Γ (pi A B) (univ l)
  | lam {Ψ Φ Γ A B t l} : HasTy Ψ Φ Γ (pi A B) (univ l) → HasTy Ψ Φ (A :: Γ) t B →
      HasTy Ψ Φ Γ (lam A t) (pi A B)
  | app {Ψ Φ Γ A B f a} : HasTy Ψ Φ Γ f (pi A B) → HasTy Ψ Φ Γ a A →
      HasTy Ψ Φ Γ (app f a) (B.inst a)
  /- Σ -/
  | sigma {Ψ Φ Γ A B l} : HasTy Ψ Φ Γ A (univ l) → HasTy Ψ Φ (A :: Γ) B (univ l) →
      HasTy Ψ Φ Γ (sigma A B) (univ l)
  | pair {Ψ Φ Γ A B a b l} : HasTy Ψ Φ Γ (sigma A B) (univ l) → HasTy Ψ Φ Γ a A →
      HasTy Ψ Φ Γ b (B.inst a) → HasTy Ψ Φ Γ (pair a b) (sigma A B)
  | fst {Ψ Φ Γ A B p} : HasTy Ψ Φ Γ p (sigma A B) → HasTy Ψ Φ Γ (fst p) A
  | snd {Ψ Φ Γ A B p} : HasTy Ψ Φ Γ p (sigma A B) → HasTy Ψ Φ Γ (snd p) (B.inst (fst p))
  /- paths and interval functions -/
  | path {Ψ Φ Γ A a b l} : HasTy (Ψ + 1) Φ.shift Γ.dshift A (univ l) →
      HasTy Ψ Φ Γ a (A.dinst .zero) → HasTy Ψ Φ Γ b (A.dinst .one) →
      HasTy Ψ Φ Γ (path A a b) (univ l)
  | plam {Ψ Φ Γ A a b t l} : HasTy Ψ Φ Γ (path A a b) (univ l) →
      HasTy (Ψ + 1) Φ.shift Γ.dshift t A →
      EqTm Ψ Φ Γ (t.dinst .zero) a (A.dinst .zero) → EqTm Ψ Φ Γ (t.dinst .one) b (A.dinst .one) →
      HasTy Ψ Φ Γ (plam t) (path A a b)
  | papp {Ψ Φ Γ A a b p r} : HasTy Ψ Φ Γ p (path A a b) → r.Scoped Ψ →
      HasTy Ψ Φ Γ (papp p r) (A.dinst r)
  | ipi {Ψ Φ Γ A l} : Wf Ψ Φ Γ → HasTy (Ψ + 1) Φ.shift Γ.dshift A (univ l) →
      HasTy Ψ Φ Γ (ipi A) (univ l)
  | ilam {Ψ Φ Γ A t l} : HasTy Ψ Φ Γ (ipi A) (univ l) → HasTy (Ψ + 1) Φ.shift Γ.dshift t A →
      HasTy Ψ Φ Γ (plam t) (ipi A)
  | iapp {Ψ Φ Γ A p r} : HasTy Ψ Φ Γ p (ipi A) → r.Scoped Ψ →
      HasTy Ψ Φ Γ (papp p r) (A.dinst r)
  /- systems -/
  | split {Ψ Φ Γ A φ ψ t u l} : φ.Scoped Ψ → ψ.Scoped Ψ → I.Entails Φ (.or φ ψ) →
      HasTy Ψ Φ Γ A (univ l) →
      HasTy Ψ (cof Φ φ) Γ t A → HasTy Ψ (cof Φ ψ) Γ u A → EqTm Ψ (cof (cof Φ φ) ψ) Γ t u A →
      HasTy Ψ Φ Γ (split φ t ψ u) A
  | abort {Ψ Φ Γ A l} : I.Entails Φ .zero → HasTy Ψ Φ Γ A (univ l) → HasTy Ψ Φ Γ abort A
  /- Kan operations -/
  | transp {Ψ Φ Γ A φ a l} : HasTy (Ψ + 1) Φ.shift Γ.dshift A (univ l) → φ.Scoped Ψ →
      EqTm (Ψ + 1) (cof Φ φ).shift Γ.dshift A (A.dinst .zero).dshift (univ l) →
      HasTy Ψ Φ Γ a (A.dinst .zero) → HasTy Ψ Φ Γ (transp A φ a) (A.dinst .one)
  | hcomp {Ψ Φ Γ A φ u a l} : HasTy Ψ Φ Γ A (univ l) → φ.Scoped Ψ →
      HasTy (Ψ + 1) (cof Φ φ).shift Γ.dshift u A.dshift → HasTy Ψ Φ Γ a A →
      EqTm Ψ (cof Φ φ) Γ (u.dinst .zero) a A → HasTy Ψ Φ Γ (hcomp A φ u a) A

/-- Judgmental equality in the core fragment. -/
inductive EqTm : Nat → I → Ctx → Tm → Tm → Tm → Prop
  /- equivalence and structure -/
  | refl {Ψ Φ Γ t A} : HasTy Ψ Φ Γ t A → EqTm Ψ Φ Γ t t A
  | symm {Ψ Φ Γ t u A} : EqTm Ψ Φ Γ t u A → EqTm Ψ Φ Γ u t A
  | trans {Ψ Φ Γ t u v A} : EqTm Ψ Φ Γ t u A → EqTm Ψ Φ Γ u v A → EqTm Ψ Φ Γ t v A
  | conv {Ψ Φ Γ t u A B l} : EqTm Ψ Φ Γ t u A → EqTm Ψ Φ Γ A B (univ l) → EqTm Ψ Φ Γ t u B
  | restrict {Ψ Φ Φ' Γ t u A} : Φ'.Scoped Ψ → I.Entails Φ' Φ → EqTm Ψ Φ Γ t u A →
      EqTm Ψ Φ' Γ t u A
  | cumul {Ψ Φ Γ A B l} : l + 1 ≤ maxLevel → EqTm Ψ Φ Γ A B (univ l) →
      EqTm Ψ Φ Γ A B (univ (l + 1))
  /- cofibrations -/
  | absurd {Ψ Φ Γ t u A} : I.Entails Φ .zero → HasTy Ψ Φ Γ t A → HasTy Ψ Φ Γ u A →
      EqTm Ψ Φ Γ t u A
  | local {Ψ Φ Γ φ ψ t u A} : φ.Scoped Ψ → ψ.Scoped Ψ → I.Entails Φ (.or φ ψ) →
      HasTy Ψ Φ Γ t A → HasTy Ψ Φ Γ u A →
      EqTm Ψ (cof Φ φ) Γ t u A → EqTm Ψ (cof Φ ψ) Γ t u A → EqTm Ψ Φ Γ t u A
  | face {Ψ Φ Γ t A i d l} : i < Ψ → I.Entails Φ (I.lit i d) → HasTy Ψ Φ Γ A (univ l) →
      HasTy Ψ Φ Γ t A → EqTm Ψ Φ Γ t (t.dset i (I.ofDir d)) A
  | faceU {Ψ Φ Γ t i d l} : i < Ψ → I.Entails Φ (I.lit i d) → HasTy Ψ Φ Γ t (univ l) →
      EqTm Ψ Φ Γ t (t.dset i (I.ofDir d)) (univ l)
  /- congruence -/
  | pi {Ψ Φ Γ A A' B B' l} : EqTm Ψ Φ Γ A A' (univ l) → EqTm Ψ Φ (A :: Γ) B B' (univ l) →
      EqTm Ψ Φ Γ (pi A B) (pi A' B') (univ l)
  | lam {Ψ Φ Γ A B t t' l} : HasTy Ψ Φ Γ (pi A B) (univ l) → EqTm Ψ Φ (A :: Γ) t t' B →
      EqTm Ψ Φ Γ (lam A t) (lam A t') (pi A B)
  | app {Ψ Φ Γ A B f f' a a'} : EqTm Ψ Φ Γ f f' (pi A B) → EqTm Ψ Φ Γ a a' A →
      EqTm Ψ Φ Γ (app f a) (app f' a') (B.inst a)
  | sigma {Ψ Φ Γ A A' B B' l} : EqTm Ψ Φ Γ A A' (univ l) → EqTm Ψ Φ (A :: Γ) B B' (univ l) →
      EqTm Ψ Φ Γ (sigma A B) (sigma A' B') (univ l)
  | pair {Ψ Φ Γ A B a a' b b' l} : HasTy Ψ Φ Γ (sigma A B) (univ l) → EqTm Ψ Φ Γ a a' A →
      EqTm Ψ Φ Γ b b' (B.inst a) → EqTm Ψ Φ Γ (pair a b) (pair a' b') (sigma A B)
  | fst {Ψ Φ Γ A B p p'} : EqTm Ψ Φ Γ p p' (sigma A B) → EqTm Ψ Φ Γ (fst p) (fst p') A
  | snd {Ψ Φ Γ A B p p'} : EqTm Ψ Φ Γ p p' (sigma A B) →
      EqTm Ψ Φ Γ (snd p) (snd p') (B.inst (fst p))
  | path {Ψ Φ Γ A A' a a' b b' l} : EqTm (Ψ + 1) Φ.shift Γ.dshift A A' (univ l) →
      EqTm Ψ Φ Γ a a' (A.dinst .zero) → EqTm Ψ Φ Γ b b' (A.dinst .one) →
      EqTm Ψ Φ Γ (path A a b) (path A' a' b') (univ l)
  | plam {Ψ Φ Γ A a b t t' l} : HasTy Ψ Φ Γ (path A a b) (univ l) →
      HasTy Ψ Φ Γ (plam t) (path A a b) → HasTy Ψ Φ Γ (plam t') (path A a b) →
      EqTm (Ψ + 1) Φ.shift Γ.dshift t t' A → EqTm Ψ Φ Γ (plam t) (plam t') (path A a b)
  | papp {Ψ Φ Γ A a b p p' r r'} : EqTm Ψ Φ Γ p p' (path A a b) → r.Scoped Ψ → r'.Scoped Ψ →
      I.Eq r r' → EqTm Ψ Φ Γ (papp p r) (papp p' r') (A.dinst r)
  | split {Ψ Φ Γ A φ ψ t t' u u'} : HasTy Ψ Φ Γ (split φ t ψ u) A →
      HasTy Ψ Φ Γ (split φ t' ψ u') A →
      EqTm Ψ (cof Φ φ) Γ t t' A → EqTm Ψ (cof Φ ψ) Γ u u' A →
      EqTm Ψ Φ Γ (split φ t ψ u) (split φ t' ψ u') A
  | transp {Ψ Φ Γ A A' φ φ' a a' l} : HasTy Ψ Φ Γ (transp A φ a) (A.dinst .one) →
      HasTy Ψ Φ Γ (transp A' φ' a') (A.dinst .one) →
      EqTm (Ψ + 1) Φ.shift Γ.dshift A A' (univ l) → I.Entails φ φ' → I.Entails φ' φ →
      EqTm Ψ Φ Γ a a' (A.dinst .zero) → EqTm Ψ Φ Γ (transp A φ a) (transp A' φ' a') (A.dinst .one)
  | hcomp {Ψ Φ Γ A A' φ φ' u u' a a' l} : HasTy Ψ Φ Γ (hcomp A φ u a) A →
      HasTy Ψ Φ Γ (hcomp A' φ' u' a') A → EqTm Ψ Φ Γ A A' (univ l) →
      I.Entails φ φ' → I.Entails φ' φ →
      EqTm (Ψ + 1) (cof Φ φ).shift Γ.dshift u u' A.dshift → EqTm Ψ Φ Γ a a' A →
      EqTm Ψ Φ Γ (hcomp A φ u a) (hcomp A' φ' u' a') A
  | ipi {Ψ Φ Γ A A' l} : Wf Ψ Φ Γ → EqTm (Ψ + 1) Φ.shift Γ.dshift A A' (univ l) →
      EqTm Ψ Φ Γ (ipi A) (ipi A') (univ l)
  | ilam {Ψ Φ Γ A t t' l} : HasTy Ψ Φ Γ (ipi A) (univ l) →
      EqTm (Ψ + 1) Φ.shift Γ.dshift t t' A → EqTm Ψ Φ Γ (plam t) (plam t') (ipi A)
  | iapp {Ψ Φ Γ A p p' r r'} : EqTm Ψ Φ Γ p p' (ipi A) → r.Scoped Ψ → r'.Scoped Ψ →
      I.Eq r r' → EqTm Ψ Φ Γ (papp p r) (papp p' r') (A.dinst r)
  /- injectivity of type formers -/
  | piInjDom {Ψ Φ Γ A A' B B' l} : EqTm Ψ Φ Γ (pi A B) (pi A' B') (univ l) →
      EqTm Ψ Φ Γ A A' (univ l)
  | piInjCod {Ψ Φ Γ A A' B B' a l} : EqTm Ψ Φ Γ (pi A B) (pi A' B') (univ l) →
      HasTy Ψ Φ Γ a A → EqTm Ψ Φ Γ (B.inst a) (B'.inst a) (univ l)
  | sigmaInjDom {Ψ Φ Γ A A' B B' l} : EqTm Ψ Φ Γ (sigma A B) (sigma A' B') (univ l) →
      EqTm Ψ Φ Γ A A' (univ l)
  | sigmaInjCod {Ψ Φ Γ A A' B B' a l} : EqTm Ψ Φ Γ (sigma A B) (sigma A' B') (univ l) →
      HasTy Ψ Φ Γ a A → EqTm Ψ Φ Γ (B.inst a) (B'.inst a) (univ l)
  | pathInjLine {Ψ Φ Γ A A' a a' b b' r l} : EqTm Ψ Φ Γ (path A a b) (path A' a' b') (univ l) →
      r.Scoped Ψ → EqTm Ψ Φ Γ (A.dinst r) (A'.dinst r) (univ l)
  | pathInjLeft {Ψ Φ Γ A A' a a' b b' l} : EqTm Ψ Φ Γ (path A a b) (path A' a' b') (univ l) →
      EqTm Ψ Φ Γ a a' (A.dinst .zero)
  | pathInjRight {Ψ Φ Γ A A' a a' b b' l} : EqTm Ψ Φ Γ (path A a b) (path A' a' b') (univ l) →
      EqTm Ψ Φ Γ b b' (A.dinst .one)
  | ipiInj {Ψ Φ Γ A A' r l} : EqTm Ψ Φ Γ (ipi A) (ipi A') (univ l) →
      r.Scoped Ψ → EqTm Ψ Φ Γ (A.dinst r) (A'.dinst r) (univ l)
  /- no-confusion of type formers -/
  | noConf {Ψ Φ Γ X Y l t u T} : X.headClash Y = true → EqTm Ψ Φ Γ X Y (univ l) →
      HasTy Ψ Φ Γ t T → HasTy Ψ Φ Γ u T → EqTm Ψ Φ Γ t u T
  /- β, η, and path endpoints -/
  | piBeta {Ψ Φ Γ A t a T} : HasTy Ψ Φ Γ (app (lam A t) a) T →
      EqTm Ψ Φ Γ (app (lam A t) a) (t.inst a) T
  | piEta {Ψ Φ Γ A B f} : HasTy Ψ Φ Γ f (pi A B) →
      EqTm Ψ Φ Γ f (lam A (app f.shift (var 0))) (pi A B)
  | fstBeta {Ψ Φ Γ a b T} : HasTy Ψ Φ Γ (fst (pair a b)) T → EqTm Ψ Φ Γ (fst (pair a b)) a T
  | sndBeta {Ψ Φ Γ a b T} : HasTy Ψ Φ Γ (snd (pair a b)) T → EqTm Ψ Φ Γ (snd (pair a b)) b T
  | sigmaEta {Ψ Φ Γ A B p} : HasTy Ψ Φ Γ p (sigma A B) →
      EqTm Ψ Φ Γ p (pair (fst p) (snd p)) (sigma A B)
  | pathBeta {Ψ Φ Γ t r T} : HasTy Ψ Φ Γ (papp (plam t) r) T →
      EqTm Ψ Φ Γ (papp (plam t) r) (t.dinst r) T
  | pathEta {Ψ Φ Γ A a b p} : HasTy Ψ Φ Γ p (path A a b) →
      EqTm Ψ Φ Γ p (plam (papp p.dshift (.var 0))) (path A a b)
  | ipiEta {Ψ Φ Γ A p} : HasTy Ψ Φ Γ p (ipi A) →
      EqTm Ψ Φ Γ p (plam (papp p.dshift (.var 0))) (ipi A)
  | pathZero {Ψ Φ Γ A a b p} : HasTy Ψ Φ Γ p (path A a b) →
      EqTm Ψ Φ Γ (papp p .zero) a (A.dinst .zero)
  | pathOne {Ψ Φ Γ A a b p} : HasTy Ψ Φ Γ p (path A a b) →
      EqTm Ψ Φ Γ (papp p .one) b (A.dinst .one)
  /- systems -/
  | splitL {Ψ Φ Γ φ ψ t u T} : I.Entails Φ φ → HasTy Ψ Φ Γ (split φ t ψ u) T →
      EqTm Ψ Φ Γ (split φ t ψ u) t T
  | splitR {Ψ Φ Γ φ ψ t u T} : I.Entails Φ ψ → HasTy Ψ Φ Γ (split φ t ψ u) T →
      EqTm Ψ Φ Γ (split φ t ψ u) u T
  /- Kan boundaries and computation -/
  | transpFace {Ψ Φ Γ A φ a T} : I.Entails Φ φ → HasTy Ψ Φ Γ (transp A φ a) T →
      EqTm Ψ Φ Γ (transp A φ a) a T
  | hcompFace {Ψ Φ Γ A φ u a T} : I.Entails Φ φ → HasTy Ψ Φ Γ (hcomp A φ u a) T →
      EqTm Ψ Φ Γ (hcomp A φ u a) (u.dinst .one) T
  | transpU {Ψ Φ Γ l φ a T} : HasTy Ψ Φ Γ (transp (univ l) φ a) T →
      EqTm Ψ Φ Γ (transp (univ l) φ a) a T
  | transpPi {Ψ Φ Γ A B φ u0 T} : HasTy Ψ Φ Γ (transp (pi A B) φ u0) T →
      EqTm Ψ Φ Γ (transp (pi A B) φ u0) (transpPi A B φ u0) T
  | transpSigma {Ψ Φ Γ A B φ u0 T} : HasTy Ψ Φ Γ (transp (sigma A B) φ u0) T →
      EqTm Ψ Φ Γ (transp (sigma A B) φ u0) (transpSigma A B φ u0) T
  | transpPath {Ψ Φ Γ A a b φ p0 T} : HasTy Ψ Φ Γ (transp (path A a b) φ p0) T →
      EqTm Ψ Φ Γ (transp (path A a b) φ p0) (transpPath A a b φ p0) T
  | transpIPi {Ψ Φ Γ A φ u0 T} : HasTy Ψ Φ Γ (transp (ipi A) φ u0) T →
      EqTm Ψ Φ Γ (transp (ipi A) φ u0) (transpIPi A φ u0) T
  | hcompIPi {Ψ Φ Γ A φ u u0 T} : HasTy Ψ Φ Γ (hcomp (ipi A) φ u u0) T →
      EqTm Ψ Φ Γ (hcomp (ipi A) φ u u0) (hcompIPi A φ u u0) T
  | hcompPi {Ψ Φ Γ A B φ u u0 T} : HasTy Ψ Φ Γ (hcomp (pi A B) φ u u0) T →
      EqTm Ψ Φ Γ (hcomp (pi A B) φ u u0) (hcompPi A B φ u u0) T
  | hcompSigma {Ψ Φ Γ A B φ u u0 T} : HasTy Ψ Φ Γ (hcomp (sigma A B) φ u u0) T →
      EqTm Ψ Φ Γ (hcomp (sigma A B) φ u u0) (hcompSigma A B φ u u0) T
  | hcompPath {Ψ Φ Γ A a b φ u p0 T} : HasTy Ψ Φ Γ (hcomp (path A a b) φ u p0) T →
      EqTm Ψ Φ Γ (hcomp (path A a b) φ u p0) (hcompPath A a b φ u p0) T

end

end LyrenSoundness.SetModel
