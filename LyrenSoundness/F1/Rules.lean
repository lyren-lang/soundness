import LyrenSoundness.F1.Syntax
import LyrenSoundness.Numbers.Orders
import LyrenSoundness.Numbers.Induction

/-!
# F1 typing, conversion, and unit well-formedness rules

The complete F1 rule system (`ua`-free Lyren):
- Core cubical dependent type theory (`U_0..U_4`, `Π`, `Σ`, `PathP`, `(i : I) → A`,
  systems `split`/`abort`, Kan `transp`/`hcomp` with CHM computation rules)
- Natural numbers with normal-form conversion (`sameNumber` from `Numbers.Forms`) and
  `natElim` (step rules + `recur` normal-form steps)
- Order types (`x ≤ y`) with `leRefl`, `leBound`, `leAdd`, `leMul`, `leScale`, `leRefute`,
  and proof irrelevance (`leIrr`)
- `bool` with `boolElim`, `u32`
- Identity types (`Id A a b`) with `idRefl` and `idElim` computing strictly on `idRefl`
- Global definitions (transparent or opaque) and ordinary parameterized inductive types (`data`)
-/

namespace LyrenSoundness.F1

open KubusCore (I maxLevel)

mutual

/-- Context well-formedness under signature `S`, dimension count `Ψ`, and cofibration `Φ`. -/
inductive Wf (S : Sig) : Nat → I → Ctx → Prop
  | nil {Ψ Φ} : Φ.Scoped Ψ → Wf S Ψ Φ []
  | cons {Ψ Φ Γ A l} : HasTy S Ψ Φ Γ A (.univ l) → Wf S Ψ Φ (A :: Γ)

/-- Typing judgments in F1. -/
inductive HasTy (S : Sig) : Nat → I → Ctx → Tm → Tm → Prop
  /- structural -/
  | var {Ψ Φ Γ x A} : Wf S Ψ Φ Γ → Γ.lookup x = some A → HasTy S Ψ Φ Γ (.var x) A
  | conv {Ψ Φ Γ t A B l} : HasTy S Ψ Φ Γ t A → EqTm S Ψ Φ Γ A B (.univ l) → HasTy S Ψ Φ Γ t B
  | restrict {Ψ Φ Φ' Γ t A} : Φ'.Scoped Ψ → I.Entails Φ' Φ → HasTy S Ψ Φ Γ t A →
      HasTy S Ψ Φ' Γ t A
  | wk {Ψ Φ Γ t A B l} : HasTy S Ψ Φ Γ t A → HasTy S Ψ Φ Γ B (.univ l) →
      HasTy S Ψ Φ (B :: Γ) t.shift A.shift
  | dwk {Ψ Φ Γ t A} : HasTy S Ψ Φ Γ t A → HasTy S (Ψ + 1) Φ.shift Γ.dshift t.dshift A.dshift
  | inst {Ψ Φ Γ A t B a} : HasTy S Ψ Φ (A :: Γ) t B → HasTy S Ψ Φ Γ a A →
      HasTy S Ψ Φ Γ (t.inst a) (B.inst a)
  | dinst {Ψ Φ Γ t A r} : HasTy S (Ψ + 1) Φ.shift Γ.dshift t A → r.Scoped Ψ →
      HasTy S Ψ Φ Γ (t.dinst r) (A.dinst r)
  | ctxConv {Ψ Φ Γ A B t C l} : HasTy S Ψ Φ (A :: Γ) t C → EqTm S Ψ Φ Γ A B (.univ l) →
      HasTy S Ψ Φ (B :: Γ) t C
  | eqL {Ψ Φ Γ t u A} : EqTm S Ψ Φ Γ t u A → HasTy S Ψ Φ Γ t A
  | eqR {Ψ Φ Γ t u A} : EqTm S Ψ Φ Γ t u A → HasTy S Ψ Φ Γ u A
  /- global definitions -/
  | constTy {Ψ Φ Γ} {k : Nat} {ty lvl body op} : S[k]? = some (.defDecl ty lvl body op) →
      Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ ty (.univ lvl)
  | const {Ψ Φ Γ} {k : Nat} {ty lvl body op} : S[k]? = some (.defDecl ty lvl body op) →
      Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ (.const k) ty
  /- universes -/
  | univ {Ψ Φ Γ l} : l + 1 ≤ maxLevel → Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ (.univ l) (.univ (l + 1))
  | cumul {Ψ Φ Γ A l} : l + 1 ≤ maxLevel → HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ A (.univ (l + 1))
  /- Π -/
  | pi {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ A (.univ l) → HasTy S Ψ Φ (A :: Γ) B (.univ l) →
      HasTy S Ψ Φ Γ (.pi A B) (.univ l)
  | piDom {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ (.pi A B) (.univ l) → HasTy S Ψ Φ Γ A (.univ l)
  | piCod {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ (.pi A B) (.univ l) → HasTy S Ψ Φ (A :: Γ) B (.univ l)
  | lam {Ψ Φ Γ A B t l} : HasTy S Ψ Φ Γ (.pi A B) (.univ l) → HasTy S Ψ Φ (A :: Γ) t B →
      HasTy S Ψ Φ Γ (.lam A t) (.pi A B)
  | app {Ψ Φ Γ A B f a} : HasTy S Ψ Φ Γ f (.pi A B) → HasTy S Ψ Φ Γ a A →
      HasTy S Ψ Φ Γ (.app f a) (B.inst a)
  /- Σ -/
  | sigma {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ A (.univ l) → HasTy S Ψ Φ (A :: Γ) B (.univ l) →
      HasTy S Ψ Φ Γ (.sigma A B) (.univ l)
  | sigmaDom {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ (.sigma A B) (.univ l) → HasTy S Ψ Φ Γ A (.univ l)
  | sigmaCod {Ψ Φ Γ A B l} : HasTy S Ψ Φ Γ (.sigma A B) (.univ l) →
      HasTy S Ψ Φ (A :: Γ) B (.univ l)
  | pair {Ψ Φ Γ A B a b l} : HasTy S Ψ Φ Γ (.sigma A B) (.univ l) → HasTy S Ψ Φ Γ a A →
      HasTy S Ψ Φ Γ b (B.inst a) → HasTy S Ψ Φ Γ (.pair a b) (.sigma A B)
  | fst {Ψ Φ Γ A B p} : HasTy S Ψ Φ Γ p (.sigma A B) → HasTy S Ψ Φ Γ (.fst p) A
  | snd {Ψ Φ Γ A B p} : HasTy S Ψ Φ Γ p (.sigma A B) → HasTy S Ψ Φ Γ (.snd p) (B.inst (.fst p))
  /- paths and interval functions -/
  | path {Ψ Φ Γ A a b l} : HasTy S (Ψ + 1) Φ.shift Γ.dshift A (.univ l) →
      HasTy S Ψ Φ Γ a (A.dinst .zero) → HasTy S Ψ Φ Γ b (A.dinst .one) →
      HasTy S Ψ Φ Γ (.path A a b) (.univ l)
  | pathLine {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.path A a b) (.univ l) →
      HasTy S (Ψ + 1) Φ.shift Γ.dshift A (.univ l)
  | pathLeft {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.path A a b) (.univ l) →
      HasTy S Ψ Φ Γ a (A.dinst .zero)
  | pathRight {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.path A a b) (.univ l) →
      HasTy S Ψ Φ Γ b (A.dinst .one)
  | plam {Ψ Φ Γ A a b t l} : HasTy S Ψ Φ Γ (.path A a b) (.univ l) →
      HasTy S (Ψ + 1) Φ.shift Γ.dshift t A →
      EqTm S Ψ Φ Γ (t.dinst .zero) a (A.dinst .zero) →
      EqTm S Ψ Φ Γ (t.dinst .one) b (A.dinst .one) →
      HasTy S Ψ Φ Γ (.plam t) (.path A a b)
  | papp {Ψ Φ Γ A a b p r} : HasTy S Ψ Φ Γ p (.path A a b) → r.Scoped Ψ →
      HasTy S Ψ Φ Γ (.papp p r) (A.dinst r)
  | ipi {Ψ Φ Γ A l} : Wf S Ψ Φ Γ → HasTy S (Ψ + 1) Φ.shift Γ.dshift A (.univ l) →
      HasTy S Ψ Φ Γ (.ipi A) (.univ l)
  | ipiBody {Ψ Φ Γ A l} : HasTy S Ψ Φ Γ (.ipi A) (.univ l) →
      HasTy S (Ψ + 1) Φ.shift Γ.dshift A (.univ l)
  | ilam {Ψ Φ Γ A t l} : HasTy S Ψ Φ Γ (.ipi A) (.univ l) →
      HasTy S (Ψ + 1) Φ.shift Γ.dshift t A → HasTy S Ψ Φ Γ (.plam t) (.ipi A)
  | iapp {Ψ Φ Γ A p r} : HasTy S Ψ Φ Γ p (.ipi A) → r.Scoped Ψ →
      HasTy S Ψ Φ Γ (.papp p r) (A.dinst r)
  /- systems -/
  | split {Ψ Φ Γ A φ ψ t u l} : φ.Scoped Ψ → ψ.Scoped Ψ → I.Entails Φ (.or φ ψ) →
      HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ (cof Φ φ) Γ t A → HasTy S Ψ (cof Φ ψ) Γ u A →
      EqTm S Ψ (cof (cof Φ φ) ψ) Γ t u A →
      HasTy S Ψ Φ Γ (.split φ t ψ u) A
  | abort {Ψ Φ Γ A l} : I.Entails Φ .zero → HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ .abort A
  /- Kan operations -/
  | transp {Ψ Φ Γ A φ a l} : HasTy S (Ψ + 1) Φ.shift Γ.dshift A (.univ l) → φ.Scoped Ψ →
      EqTm S (Ψ + 1) (cof Φ φ).shift Γ.dshift A (A.dinst .zero).dshift (.univ l) →
      HasTy S Ψ Φ Γ a (A.dinst .zero) → HasTy S Ψ Φ Γ (.transp A φ a) (A.dinst .one)
  | hcomp {Ψ Φ Γ A φ u a l} : HasTy S Ψ Φ Γ A (.univ l) → φ.Scoped Ψ →
      HasTy S (Ψ + 1) (cof Φ φ).shift Γ.dshift u A.dshift → HasTy S Ψ Φ Γ a A →
      EqTm S Ψ (cof Φ φ) Γ (u.dinst .zero) a A → HasTy S Ψ Φ Γ (.hcomp A φ u a) A
  /- natural numbers -/
  | nat {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ .nat (.univ 0)
  | natLit {Ψ Φ Γ} (n : Nat) : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ (.natLit n) .nat
  | natAdd {Ψ Φ Γ x y} : HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      HasTy S Ψ Φ Γ (.natAdd x y) .nat
  | natMul {Ψ Φ Γ x y} : HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      HasTy S Ψ Φ Γ (.natMul x y) .nat
  | natElim {Ψ Φ Γ P z s n l} :
      HasTy S Ψ Φ Γ P (.pi .nat (.univ l)) →
      HasTy S Ψ Φ Γ z (.app P (.natLit 0)) →
      HasTy S Ψ Φ Γ s (.pi .nat (.pi (.app P.shift (.var 0))
        (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))))) →
      HasTy S Ψ Φ Γ n .nat →
      HasTy S Ψ Φ Γ (.natElim P z s n) (.app P n)
  /- orders (`x ≤ y`) -/
  | le {Ψ Φ Γ x y} : HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      HasTy S Ψ Φ Γ (.le x y) (.univ 0)
  | leRefl {Ψ Φ Γ x y} (conv : Tm → Tm → Bool) :
      (∀ a b, conv a b = true → EqTm S Ψ Φ Γ a b .nat) →
      HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      atMost conv (Tm.toNum x) (Tm.toNum y) = true →
      HasTy S Ψ Φ Γ (.leRefl x y) (.le x y)
  | leBound {Ψ Φ Γ a b x y p} (conv : Tm → Tm → Bool) :
      (∀ u v, conv u v = true → EqTm S Ψ Φ Γ u v .nat) →
      HasTy S Ψ Φ Γ p (.le a b) →
      HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      atMost conv (.add (Tm.toNum x) (Tm.toNum b)) (.add (Tm.toNum y) (Tm.toNum a)) = true →
      HasTy S Ψ Φ Γ (.leBound x y p) (.le x y)
  | leAdd {Ψ Φ Γ a b c d p q} :
      HasTy S Ψ Φ Γ p (.le a b) → HasTy S Ψ Φ Γ q (.le c d) →
      HasTy S Ψ Φ Γ (.leAdd p q) (.le (.natAdd a c) (.natAdd b d))
  | leMul {Ψ Φ Γ a b c d p q} :
      HasTy S Ψ Φ Γ p (.le a b) → HasTy S Ψ Φ Γ q (.le c d) →
      HasTy S Ψ Φ Γ (.leMul p q)
        (.le (.natAdd (.natMul a d) (.natMul b c)) (.natAdd (.natMul a c) (.natMul b d)))
  | leScale {Ψ Φ Γ n a b p} :
      HasTy S Ψ Φ Γ n .nat → HasTy S Ψ Φ Γ p (.le a b) →
      HasTy S Ψ Φ Γ (.leScale n p) (.le (.natMul n a) (.natMul n b))
  | leRefute {Ψ Φ Γ x y p A l} (conv : Tm → Tm → Bool) :
      (∀ u v, conv u v = true → EqTm S Ψ Φ Γ u v .nat) →
      HasTy S Ψ Φ Γ p (.le x y) →
      refuted conv (Tm.toNum x) (Tm.toNum y) = true →
      HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ (.leRefute p A) A
  /- bool and u32 -/
  | bool {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ .bool (.univ 0)
  | btrue {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ .btrue .bool
  | bfalse {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ .bfalse .bool
  | boolElim {Ψ Φ Γ P t f b l} :
      HasTy S Ψ Φ Γ P (.pi .bool (.univ l)) →
      HasTy S Ψ Φ Γ t (.app P .btrue) →
      HasTy S Ψ Φ Γ f (.app P .bfalse) →
      HasTy S Ψ Φ Γ b .bool →
      HasTy S Ψ Φ Γ (.boolElim P t f b) (.app P b)
  | u32 {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ .u32 (.univ 0)
  | u32Lit {Ψ Φ Γ} (n : UInt32) : Wf S Ψ Φ Γ → HasTy S Ψ Φ Γ (.u32Lit n) .u32
  /- identity types -/
  | idTy {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ a A → HasTy S Ψ Φ Γ b A → HasTy S Ψ Φ Γ (.idTy A a b) (.univ l)
  | idTyDom {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.idTy A a b) (.univ l) →
      HasTy S Ψ Φ Γ A (.univ l)
  | idTyLeft {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.idTy A a b) (.univ l) →
      HasTy S Ψ Φ Γ a A
  | idTyRight {Ψ Φ Γ A a b l} : HasTy S Ψ Φ Γ (.idTy A a b) (.univ l) →
      HasTy S Ψ Φ Γ b A
  | idRefl {Ψ Φ Γ A a l} : HasTy S Ψ Φ Γ A (.univ l) → HasTy S Ψ Φ Γ a A →
      HasTy S Ψ Φ Γ (.idRefl A a) (.idTy A a a)
  | idElim {Ψ Φ Γ A a P d b p l l'} :
      HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ a A →
      HasTy S Ψ Φ Γ P (.pi A (.pi (.idTy A.shift a.shift (.var 0)) (.univ l'))) →
      HasTy S Ψ Φ Γ d (.app (.app P a) (.idRefl A a)) →
      HasTy S Ψ Φ Γ b A →
      HasTy S Ψ Φ Γ p (.idTy A a b) →
      HasTy S Ψ Φ Γ (.idElim A a P d b p) (.app (.app P b) p)
  /- ordinary inductive types -/
  | data {Ψ Φ Γ} {d : Nat} {decl ps} : S[d]? = some (.dataDecl decl) →
      HasTms S Ψ Φ Γ ps decl.params →
      HasTy S Ψ Φ Γ (.data d ps) (.univ decl.level)
  | ctor {Ψ Φ Γ} {d c : Nat} {decl cdecl ps nrArgs recArgs} :
      S[d]? = some (.dataDecl decl) →
      decl.ctors[c]? = some cdecl →
      HasTms S Ψ Φ Γ ps decl.params →
      HasTms S Ψ Φ Γ nrArgs (instParams ps cdecl.nonRec) →
      HasRecArgs S Ψ Φ Γ recArgs cdecl.numRec (.data d ps) →
      HasTy S Ψ Φ Γ (.ctor d c ps (nrArgs.append recArgs)) (.data d ps)
  | dataElim {Ψ Φ Γ} {d : Nat} {decl ps P ms t l} :
      S[d]? = some (.dataDecl decl) →
      HasTms S Ψ Φ Γ ps decl.params →
      HasTy S Ψ Φ Γ P (.pi (.data d ps) (.univ l)) →
      HasMethods S Ψ Φ Γ d ps P decl.ctors 0 ms →
      HasTy S Ψ Φ Γ t (.data d ps) →
      HasTy S Ψ Φ Γ (.dataElim d ps P ms t) (.app P t)

/-- Typing a telescope of arguments against `Δ`. -/
inductive HasTms (S : Sig) : Nat → I → Ctx → TmList → List Tm → Prop
  | nil {Ψ Φ Γ} : Wf S Ψ Φ Γ → HasTms S Ψ Φ Γ .tnil []
  | cons {Ψ Φ Γ a ts T Δ} : HasTy S Ψ Φ Γ a T → HasTms S Ψ Φ Γ ts (instTele a Δ) →
      HasTms S Ψ Φ Γ (.tcons a ts) (T :: Δ)

/-- Typing `m` recursive arguments of type `D`. -/
inductive HasRecArgs (S : Sig) : Nat → I → Ctx → TmList → Nat → Tm → Prop
  | nil {Ψ Φ Γ D} : Wf S Ψ Φ Γ → HasRecArgs S Ψ Φ Γ .tnil 0 D
  | cons {Ψ Φ Γ r rs m D} : HasTy S Ψ Φ Γ r D → HasRecArgs S Ψ Φ Γ rs m D →
      HasRecArgs S Ψ Φ Γ (.tcons r rs) (m + 1) D

/-- Typing the eliminator methods for constructors starting at index `c`. -/
inductive HasMethods (S : Sig) : Nat → I → Ctx → Nat → TmList → Tm → List CtorDecl → Nat → TmList → Prop
  | nil {Ψ Φ Γ d ps P c} : Wf S Ψ Φ Γ → HasMethods S Ψ Φ Γ d ps P [] c .tnil
  | cons {Ψ Φ Γ d ps P cdecl rest c m ms} :
      HasTy S Ψ Φ Γ m (methodType d c ps cdecl P) →
      HasMethods S Ψ Φ Γ d ps P rest (c + 1) ms →
      HasMethods S Ψ Φ Γ d ps P (cdecl :: rest) c (.tcons m ms)

/-- Judgmental equality in F1. -/
inductive EqTm (S : Sig) : Nat → I → Ctx → Tm → Tm → Tm → Prop
  /- equivalence and structure -/
  | refl {Ψ Φ Γ t A} : HasTy S Ψ Φ Γ t A → EqTm S Ψ Φ Γ t t A
  | symm {Ψ Φ Γ t u A} : EqTm S Ψ Φ Γ t u A → EqTm S Ψ Φ Γ u t A
  | trans {Ψ Φ Γ t u v A} : EqTm S Ψ Φ Γ t u A → EqTm S Ψ Φ Γ u v A → EqTm S Ψ Φ Γ t v A
  | conv {Ψ Φ Γ t u A B l} : EqTm S Ψ Φ Γ t u A → EqTm S Ψ Φ Γ A B (.univ l) →
      EqTm S Ψ Φ Γ t u B
  | restrict {Ψ Φ Φ' Γ t u A} : Φ'.Scoped Ψ → I.Entails Φ' Φ → EqTm S Ψ Φ Γ t u A →
      EqTm S Ψ Φ' Γ t u A
  | wk {Ψ Φ Γ t u A B l} : EqTm S Ψ Φ Γ t u A → HasTy S Ψ Φ Γ B (.univ l) →
      EqTm S Ψ Φ (B :: Γ) t.shift u.shift A.shift
  | dwk {Ψ Φ Γ t u A} : EqTm S Ψ Φ Γ t u A →
      EqTm S (Ψ + 1) Φ.shift Γ.dshift t.dshift u.dshift A.dshift
  | inst {Ψ Φ Γ A t u B a} : EqTm S Ψ Φ (A :: Γ) t u B → HasTy S Ψ Φ Γ a A →
      EqTm S Ψ Φ Γ (t.inst a) (u.inst a) (B.inst a)
  | dinst {Ψ Φ Γ t u A r} : EqTm S (Ψ + 1) Φ.shift Γ.dshift t u A → r.Scoped Ψ →
      EqTm S Ψ Φ Γ (t.dinst r) (u.dinst r) (A.dinst r)
  | ctxConv {Ψ Φ Γ A B t u C l} : EqTm S Ψ Φ (A :: Γ) t u C → EqTm S Ψ Φ Γ A B (.univ l) →
      EqTm S Ψ Φ (B :: Γ) t u C
  | cumul {Ψ Φ Γ A B l} : l + 1 ≤ maxLevel → EqTm S Ψ Φ Γ A B (.univ l) →
      EqTm S Ψ Φ Γ A B (.univ (l + 1))
  /- global definitions (δ-reduction for transparent definitions only) -/
  | constDelta {Ψ Φ Γ} {k : Nat} {ty lvl body} : S[k]? = some (.defDecl ty lvl body false) →
      Wf S Ψ Φ Γ → EqTm S Ψ Φ Γ (.const k) body ty
  /- cofibrations -/
  | absurd {Ψ Φ Γ t u A} : I.Entails Φ .zero → HasTy S Ψ Φ Γ t A → HasTy S Ψ Φ Γ u A →
      EqTm S Ψ Φ Γ t u A
  | local {Ψ Φ Γ φ ψ t u A} : φ.Scoped Ψ → ψ.Scoped Ψ → I.Entails Φ (.or φ ψ) →
      HasTy S Ψ Φ Γ t A → HasTy S Ψ Φ Γ u A →
      EqTm S Ψ (cof Φ φ) Γ t u A → EqTm S Ψ (cof Φ ψ) Γ t u A → EqTm S Ψ Φ Γ t u A
  | face {Ψ Φ Γ t A i d l} : i < Ψ → I.Entails Φ (I.lit i d) → HasTy S Ψ Φ Γ A (.univ l) →
      HasTy S Ψ Φ Γ t A → EqTm S Ψ Φ Γ t (t.dset i (I.ofDir d)) A
  | faceU {Ψ Φ Γ t i d l} : i < Ψ → I.Entails Φ (I.lit i d) → HasTy S Ψ Φ Γ t (.univ l) →
      EqTm S Ψ Φ Γ t (t.dset i (I.ofDir d)) (.univ l)
  /- congruence -/
  | pi {Ψ Φ Γ A A' B B' l} : EqTm S Ψ Φ Γ A A' (.univ l) →
      EqTm S Ψ Φ (A :: Γ) B B' (.univ l) → EqTm S Ψ Φ Γ (.pi A B) (.pi A' B') (.univ l)
  | lam {Ψ Φ Γ A B t t' l} : HasTy S Ψ Φ Γ (.pi A B) (.univ l) →
      EqTm S Ψ Φ (A :: Γ) t t' B → EqTm S Ψ Φ Γ (.lam A t) (.lam A t') (.pi A B)
  | app {Ψ Φ Γ A B f f' a a'} : EqTm S Ψ Φ Γ f f' (.pi A B) → EqTm S Ψ Φ Γ a a' A →
      EqTm S Ψ Φ Γ (.app f a) (.app f' a') (B.inst a)
  | sigma {Ψ Φ Γ A A' B B' l} : EqTm S Ψ Φ Γ A A' (.univ l) →
      EqTm S Ψ Φ (A :: Γ) B B' (.univ l) → EqTm S Ψ Φ Γ (.sigma A B) (.sigma A' B') (.univ l)
  | pair {Ψ Φ Γ A B a a' b b' l} : HasTy S Ψ Φ Γ (.sigma A B) (.univ l) →
      EqTm S Ψ Φ Γ a a' A → EqTm S Ψ Φ Γ b b' (B.inst a) →
      EqTm S Ψ Φ Γ (.pair a b) (.pair a' b') (.sigma A B)
  | fst {Ψ Φ Γ A B p p'} : EqTm S Ψ Φ Γ p p' (.sigma A B) →
      EqTm S Ψ Φ Γ (.fst p) (.fst p') A
  | snd {Ψ Φ Γ A B p p'} : EqTm S Ψ Φ Γ p p' (.sigma A B) →
      EqTm S Ψ Φ Γ (.snd p) (.snd p') (B.inst (.fst p))
  | path {Ψ Φ Γ A A' a a' b b' l} : EqTm S (Ψ + 1) Φ.shift Γ.dshift A A' (.univ l) →
      EqTm S Ψ Φ Γ a a' (A.dinst .zero) → EqTm S Ψ Φ Γ b b' (A.dinst .one) →
      EqTm S Ψ Φ Γ (.path A a b) (.path A' a' b') (.univ l)
  | plam {Ψ Φ Γ A a b t t' l} : HasTy S Ψ Φ Γ (.path A a b) (.univ l) →
      HasTy S Ψ Φ Γ (.plam t) (.path A a b) → HasTy S Ψ Φ Γ (.plam t') (.path A a b) →
      EqTm S (Ψ + 1) Φ.shift Γ.dshift t t' A → EqTm S Ψ Φ Γ (.plam t) (.plam t') (.path A a b)
  | papp {Ψ Φ Γ A a b p p' r r'} : EqTm S Ψ Φ Γ p p' (.path A a b) → r.Scoped Ψ →
      r'.Scoped Ψ → I.Eq r r' → EqTm S Ψ Φ Γ (.papp p r) (.papp p' r') (A.dinst r)
  | split {Ψ Φ Γ A φ ψ t t' u u'} : HasTy S Ψ Φ Γ (.split φ t ψ u) A →
      HasTy S Ψ Φ Γ (.split φ t' ψ u') A →
      EqTm S Ψ (cof Φ φ) Γ t t' A → EqTm S Ψ (cof Φ ψ) Γ u u' A →
      EqTm S Ψ Φ Γ (.split φ t ψ u) (.split φ t' ψ u') A
  | transp {Ψ Φ Γ A A' φ φ' a a' l} : HasTy S Ψ Φ Γ (.transp A φ a) (A.dinst .one) →
      HasTy S Ψ Φ Γ (.transp A' φ' a') (A.dinst .one) →
      EqTm S (Ψ + 1) Φ.shift Γ.dshift A A' (.univ l) → I.Entails φ φ' → I.Entails φ' φ →
      EqTm S Ψ Φ Γ a a' (A.dinst .zero) →
      EqTm S Ψ Φ Γ (.transp A φ a) (.transp A' φ' a') (A.dinst .one)
  | hcomp {Ψ Φ Γ A A' φ φ' u u' a a' l} : HasTy S Ψ Φ Γ (.hcomp A φ u a) A →
      HasTy S Ψ Φ Γ (.hcomp A' φ' u' a') A → EqTm S Ψ Φ Γ A A' (.univ l) →
      I.Entails φ φ' → I.Entails φ' φ →
      EqTm S (Ψ + 1) (cof Φ φ).shift Γ.dshift u u' A.dshift → EqTm S Ψ Φ Γ a a' A →
      EqTm S Ψ Φ Γ (.hcomp A φ u a) (.hcomp A' φ' u' a') A
  | ipi {Ψ Φ Γ A A' l} : Wf S Ψ Φ Γ → EqTm S (Ψ + 1) Φ.shift Γ.dshift A A' (.univ l) →
      EqTm S Ψ Φ Γ (.ipi A) (.ipi A') (.univ l)
  | ilam {Ψ Φ Γ A t t' l} : HasTy S Ψ Φ Γ (.ipi A) (.univ l) →
      EqTm S (Ψ + 1) Φ.shift Γ.dshift t t' A → EqTm S Ψ Φ Γ (.plam t) (.plam t') (.ipi A)
  | iapp {Ψ Φ Γ A p p' r r'} : EqTm S Ψ Φ Γ p p' (.ipi A) → r.Scoped Ψ → r'.Scoped Ψ →
      I.Eq r r' → EqTm S Ψ Φ Γ (.papp p r) (.papp p' r') (A.dinst r)
  /- injectivity of type formers -/
  | piInjDom {Ψ Φ Γ A A' B B' l} : EqTm S Ψ Φ Γ (.pi A B) (.pi A' B') (.univ l) →
      EqTm S Ψ Φ Γ A A' (.univ l)
  | piInjCod {Ψ Φ Γ A A' B B' a l} : EqTm S Ψ Φ Γ (.pi A B) (.pi A' B') (.univ l) →
      HasTy S Ψ Φ Γ a A → EqTm S Ψ Φ Γ (B.inst a) (B'.inst a) (.univ l)
  | sigmaInjDom {Ψ Φ Γ A A' B B' l} : EqTm S Ψ Φ Γ (.sigma A B) (.sigma A' B') (.univ l) →
      EqTm S Ψ Φ Γ A A' (.univ l)
  | sigmaInjCod {Ψ Φ Γ A A' B B' a l} : EqTm S Ψ Φ Γ (.sigma A B) (.sigma A' B') (.univ l) →
      HasTy S Ψ Φ Γ a A → EqTm S Ψ Φ Γ (B.inst a) (B'.inst a) (.univ l)
  | pathInjLine {Ψ Φ Γ A A' a a' b b' r l} :
      EqTm S Ψ Φ Γ (.path A a b) (.path A' a' b') (.univ l) → r.Scoped Ψ →
      EqTm S Ψ Φ Γ (A.dinst r) (A'.dinst r) (.univ l)
  | pathInjLeft {Ψ Φ Γ A A' a a' b b' l} :
      EqTm S Ψ Φ Γ (.path A a b) (.path A' a' b') (.univ l) →
      EqTm S Ψ Φ Γ a a' (A.dinst .zero)
  | pathInjRight {Ψ Φ Γ A A' a a' b b' l} :
      EqTm S Ψ Φ Γ (.path A a b) (.path A' a' b') (.univ l) →
      EqTm S Ψ Φ Γ b b' (A.dinst .one)
  | ipiInj {Ψ Φ Γ A A' r l} : EqTm S Ψ Φ Γ (.ipi A) (.ipi A') (.univ l) → r.Scoped Ψ →
      EqTm S Ψ Φ Γ (A.dinst r) (A'.dinst r) (.univ l)
  | idInjDom {Ψ Φ Γ A A' a a' b b' l} :
      EqTm S Ψ Φ Γ (.idTy A a b) (.idTy A' a' b') (.univ l) → EqTm S Ψ Φ Γ A A' (.univ l)
  | idInjLeft {Ψ Φ Γ A A' a a' b b' l} :
      EqTm S Ψ Φ Γ (.idTy A a b) (.idTy A' a' b') (.univ l) → EqTm S Ψ Φ Γ a a' A
  | idInjRight {Ψ Φ Γ A A' a a' b b' l} :
      EqTm S Ψ Φ Γ (.idTy A a b) (.idTy A' a' b') (.univ l) → EqTm S Ψ Φ Γ b b' A
  /- no-confusion of type formers -/
  | noConf {Ψ Φ Γ X Y l t u T} : X.headClash Y = true → EqTm S Ψ Φ Γ X Y (.univ l) →
      HasTy S Ψ Φ Γ t T → HasTy S Ψ Φ Γ u T → EqTm S Ψ Φ Γ t u T
  /- β, η, and path endpoints -/
  | piBeta {Ψ Φ Γ A t a T} : HasTy S Ψ Φ Γ (.app (.lam A t) a) T →
      EqTm S Ψ Φ Γ (.app (.lam A t) a) (t.inst a) T
  | piEta {Ψ Φ Γ A B f} : HasTy S Ψ Φ Γ f (.pi A B) →
      EqTm S Ψ Φ Γ f (.lam A (.app f.shift (.var 0))) (.pi A B)
  | fstBeta {Ψ Φ Γ a b T} : HasTy S Ψ Φ Γ (.fst (.pair a b)) T →
      EqTm S Ψ Φ Γ (.fst (.pair a b)) a T
  | sndBeta {Ψ Φ Γ a b T} : HasTy S Ψ Φ Γ (.snd (.pair a b)) T →
      EqTm S Ψ Φ Γ (.snd (.pair a b)) b T
  | sigmaEta {Ψ Φ Γ A B p} : HasTy S Ψ Φ Γ p (.sigma A B) →
      EqTm S Ψ Φ Γ p (.pair (.fst p) (.snd p)) (.sigma A B)
  | pathBeta {Ψ Φ Γ t r T} : HasTy S Ψ Φ Γ (.papp (.plam t) r) T →
      EqTm S Ψ Φ Γ (.papp (.plam t) r) (t.dinst r) T
  | pathEta {Ψ Φ Γ A a b p} : HasTy S Ψ Φ Γ p (.path A a b) →
      EqTm S Ψ Φ Γ p (.plam (.papp p.dshift (.var 0))) (.path A a b)
  | ipiEta {Ψ Φ Γ A p} : HasTy S Ψ Φ Γ p (.ipi A) →
      EqTm S Ψ Φ Γ p (.plam (.papp p.dshift (.var 0))) (.ipi A)
  | pathZero {Ψ Φ Γ A a b p} : HasTy S Ψ Φ Γ p (.path A a b) →
      EqTm S Ψ Φ Γ (.papp p .zero) a (A.dinst .zero)
  | pathOne {Ψ Φ Γ A a b p} : HasTy S Ψ Φ Γ p (.path A a b) →
      EqTm S Ψ Φ Γ (.papp p .one) b (A.dinst .one)
  /- systems -/
  | splitL {Ψ Φ Γ φ ψ t u T} : I.Entails Φ φ → HasTy S Ψ Φ Γ (.split φ t ψ u) T →
      EqTm S Ψ Φ Γ (.split φ t ψ u) t T
  | splitR {Ψ Φ Γ φ ψ t u T} : I.Entails Φ ψ → HasTy S Ψ Φ Γ (.split φ t ψ u) T →
      EqTm S Ψ Φ Γ (.split φ t ψ u) u T
  /- Kan boundaries and computation -/
  | transpFace {Ψ Φ Γ A φ a T} : I.Entails Φ φ → HasTy S Ψ Φ Γ (.transp A φ a) T →
      EqTm S Ψ Φ Γ (.transp A φ a) a T
  | hcompFace {Ψ Φ Γ A φ u a T} : I.Entails Φ φ → HasTy S Ψ Φ Γ (.hcomp A φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp A φ u a) (u.dinst .one) T
  | transpU {Ψ Φ Γ l φ a T} : HasTy S Ψ Φ Γ (.transp (.univ l) φ a) T →
      EqTm S Ψ Φ Γ (.transp (.univ l) φ a) a T
  | transpPi {Ψ Φ Γ A B φ u0 T} : HasTy S Ψ Φ Γ (.transp (.pi A B) φ u0) T →
      EqTm S Ψ Φ Γ (.transp (.pi A B) φ u0) (Tm.transpPi A B φ u0) T
  | transpSigma {Ψ Φ Γ A B φ u0 T} : HasTy S Ψ Φ Γ (.transp (.sigma A B) φ u0) T →
      EqTm S Ψ Φ Γ (.transp (.sigma A B) φ u0) (Tm.transpSigma A B φ u0) T
  | transpPath {Ψ Φ Γ A a b φ p0 T} : HasTy S Ψ Φ Γ (.transp (.path A a b) φ p0) T →
      EqTm S Ψ Φ Γ (.transp (.path A a b) φ p0) (Tm.transpPath A a b φ p0) T
  | transpIPi {Ψ Φ Γ A φ u0 T} : HasTy S Ψ Φ Γ (.transp (.ipi A) φ u0) T →
      EqTm S Ψ Φ Γ (.transp (.ipi A) φ u0) (Tm.transpIPi A φ u0) T
  | hcompIPi {Ψ Φ Γ A φ u u0 T} : HasTy S Ψ Φ Γ (.hcomp (.ipi A) φ u u0) T →
      EqTm S Ψ Φ Γ (.hcomp (.ipi A) φ u u0) (Tm.hcompIPi A φ u u0) T
  | hcompPi {Ψ Φ Γ A B φ u u0 T} : HasTy S Ψ Φ Γ (.hcomp (.pi A B) φ u u0) T →
      EqTm S Ψ Φ Γ (.hcomp (.pi A B) φ u u0) (Tm.hcompPi A B φ u u0) T
  | hcompSigma {Ψ Φ Γ A B φ u u0 T} : HasTy S Ψ Φ Γ (.hcomp (.sigma A B) φ u u0) T →
      EqTm S Ψ Φ Γ (.hcomp (.sigma A B) φ u u0) (Tm.hcompSigma A B φ u u0) T
  | hcompPath {Ψ Φ Γ A a b φ u p0 T} : HasTy S Ψ Φ Γ (.hcomp (.path A a b) φ u p0) T →
      EqTm S Ψ Φ Γ (.hcomp (.path A a b) φ u p0) (Tm.hcompPath A a b φ u p0) T
  /- natural numbers: normal-form conversion, induction, and Kan -/
  | natAdd {Ψ Φ Γ x x' y y'} : EqTm S Ψ Φ Γ x x' .nat → EqTm S Ψ Φ Γ y y' .nat →
      EqTm S Ψ Φ Γ (.natAdd x y) (.natAdd x' y') .nat
  | natMul {Ψ Φ Γ x x' y y'} : EqTm S Ψ Φ Γ x x' .nat → EqTm S Ψ Φ Γ y y' .nat →
      EqTm S Ψ Φ Γ (.natMul x y) (.natMul x' y') .nat
  | natConv {Ψ Φ Γ x y} (conv : Tm → Tm → Bool) :
      (∀ a b, conv a b = true → EqTm S Ψ Φ Γ a b .nat) →
      HasTy S Ψ Φ Γ x .nat → HasTy S Ψ Φ Γ y .nat →
      sameNumber conv (Tm.toNum x) (Tm.toNum y) = true →
      EqTm S Ψ Φ Γ x y .nat
  | natElim {Ψ Φ Γ P P' z z' s s' n n' l} :
      EqTm S Ψ Φ Γ P P' (.pi .nat (.univ l)) →
      EqTm S Ψ Φ Γ z z' (.app P (.natLit 0)) →
      EqTm S Ψ Φ Γ s s' (.pi .nat (.pi (.app P.shift (.var 0))
        (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))))) →
      EqTm S Ψ Φ Γ n n' .nat →
      EqTm S Ψ Φ Γ (.natElim P z s n) (.natElim P' z' s' n') (.app P n)
  | natElimZero {Ψ Φ Γ P z s T} : HasTy S Ψ Φ Γ (.natElim P z s (.natLit 0)) T →
      EqTm S Ψ Φ Γ (.natElim P z s (.natLit 0)) z T
  | natElimSucc {Ψ Φ Γ P z s n T} :
      HasTy S Ψ Φ Γ n .nat →
      HasTy S Ψ Φ Γ (.natElim P z s (.natAdd n (.natLit 1))) T →
      EqTm S Ψ Φ Γ (.natElim P z s (.natAdd n (.natLit 1)))
        (.app (.app s n) (.natElim P z s n)) T
  | natElimLitSucc {Ψ Φ Γ P z s k T} :
      HasTy S Ψ Φ Γ (.natElim P z s (.natLit (k + 1))) T →
      EqTm S Ψ Φ Γ (.natElim P z s (.natLit (k + 1)))
        (.app (.app s (.natLit k)) (.natElim P z s (.natLit k))) T
  | transpNat {Ψ Φ Γ φ a T} : HasTy S Ψ Φ Γ (.transp .nat φ a) T →
      EqTm S Ψ Φ Γ (.transp .nat φ a) a T
  | hcompNat {Ψ Φ Γ φ u a T} : HasTy S Ψ Φ Γ (.hcomp .nat φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp .nat φ u a) a T
  /- orders: congruence, proof irrelevance, and Kan -/
  | le {Ψ Φ Γ x x' y y'} : EqTm S Ψ Φ Γ x x' .nat → EqTm S Ψ Φ Γ y y' .nat →
      EqTm S Ψ Φ Γ (.le x y) (.le x' y') (.univ 0)
  | leIrr {Ψ Φ Γ x y p q} : HasTy S Ψ Φ Γ p (.le x y) → HasTy S Ψ Φ Γ q (.le x y) →
      EqTm S Ψ Φ Γ p q (.le x y)
  | transpLe {Ψ Φ Γ x y φ a T} : HasTy S Ψ Φ Γ (.transp (.le x y) φ a) T →
      EqTm S Ψ Φ Γ (.transp (.le x y) φ a) a T
  | hcompLe {Ψ Φ Γ x y φ u a T} : HasTy S Ψ Φ Γ (.hcomp (.le x y) φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp (.le x y) φ u a) a T
  /- bool and u32 -/
  | boolElim {Ψ Φ Γ P P' t t' f f' b b' l} :
      EqTm S Ψ Φ Γ P P' (.pi .bool (.univ l)) →
      EqTm S Ψ Φ Γ t t' (.app P .btrue) →
      EqTm S Ψ Φ Γ f f' (.app P .bfalse) →
      EqTm S Ψ Φ Γ b b' .bool →
      EqTm S Ψ Φ Γ (.boolElim P t f b) (.boolElim P' t' f' b') (.app P b)
  | boolElimTrue {Ψ Φ Γ P t f T} : HasTy S Ψ Φ Γ (.boolElim P t f .btrue) T →
      EqTm S Ψ Φ Γ (.boolElim P t f .btrue) t T
  | boolElimFalse {Ψ Φ Γ P t f T} : HasTy S Ψ Φ Γ (.boolElim P t f .bfalse) T →
      EqTm S Ψ Φ Γ (.boolElim P t f .bfalse) f T
  | transpBool {Ψ Φ Γ φ a T} : HasTy S Ψ Φ Γ (.transp .bool φ a) T →
      EqTm S Ψ Φ Γ (.transp .bool φ a) a T
  | hcompBool {Ψ Φ Γ φ u a T} : HasTy S Ψ Φ Γ (.hcomp .bool φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp .bool φ u a) a T
  | transpU32 {Ψ Φ Γ φ a T} : HasTy S Ψ Φ Γ (.transp .u32 φ a) T →
      EqTm S Ψ Φ Γ (.transp .u32 φ a) a T
  | hcompU32 {Ψ Φ Γ φ u a T} : HasTy S Ψ Φ Γ (.hcomp .u32 φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp .u32 φ u a) a T
  /- identity types: congruence, β on refl, and Kan -/
  | idTy {Ψ Φ Γ A A' a a' b b' l} : EqTm S Ψ Φ Γ A A' (.univ l) →
      EqTm S Ψ Φ Γ a a' A → EqTm S Ψ Φ Γ b b' A →
      EqTm S Ψ Φ Γ (.idTy A a b) (.idTy A' a' b') (.univ l)
  | idRefl {Ψ Φ Γ A A' a a' l} : EqTm S Ψ Φ Γ A A' (.univ l) → EqTm S Ψ Φ Γ a a' A →
      EqTm S Ψ Φ Γ (.idRefl A a) (.idRefl A' a') (.idTy A a a)
  | idElim {Ψ Φ Γ A A' a a' P P' d d' b b' p p' l l'} :
      EqTm S Ψ Φ Γ A A' (.univ l) →
      EqTm S Ψ Φ Γ a a' A →
      EqTm S Ψ Φ Γ P P' (.pi A (.pi (.idTy A.shift a.shift (.var 0)) (.univ l'))) →
      EqTm S Ψ Φ Γ d d' (.app (.app P a) (.idRefl A a)) →
      EqTm S Ψ Φ Γ b b' A →
      EqTm S Ψ Φ Γ p p' (.idTy A a b) →
      EqTm S Ψ Φ Γ (.idElim A a P d b p) (.idElim A' a' P' d' b' p') (.app (.app P b) p)
  | idBeta {Ψ Φ Γ A a P d T} : HasTy S Ψ Φ Γ (.idElim A a P d a (.idRefl A a)) T →
      EqTm S Ψ Φ Γ (.idElim A a P d a (.idRefl A a)) d T
  | transpId {Ψ Φ Γ A a b φ p T} : HasTy S Ψ Φ Γ (.transp (.idTy A a b) φ p) T →
      EqTm S Ψ Φ Γ (.transp (.idTy A a b) φ p) p T
  | hcompId {Ψ Φ Γ A a b φ u p T} : HasTy S Ψ Φ Γ (.hcomp (.idTy A a b) φ u p) T →
      EqTm S Ψ Φ Γ (.hcomp (.idTy A a b) φ u p) p T
  /- ordinary inductive types: congruence, β, and Kan -/
  | data {Ψ Φ Γ} {d : Nat} {decl ps ps'} : S[d]? = some (.dataDecl decl) →
      EqTms S Ψ Φ Γ ps ps' decl.params →
      EqTm S Ψ Φ Γ (.data d ps) (.data d ps') (.univ decl.level)
  | ctor {Ψ Φ Γ} {d c : Nat} {decl cdecl ps ps' nr nr' rs rs'} :
      S[d]? = some (.dataDecl decl) →
      decl.ctors[c]? = some cdecl →
      EqTms S Ψ Φ Γ ps ps' decl.params →
      EqTms S Ψ Φ Γ nr nr' (instParams ps cdecl.nonRec) →
      EqRecArgs S Ψ Φ Γ rs rs' cdecl.numRec (.data d ps) →
      EqTm S Ψ Φ Γ (.ctor d c ps (nr.append rs)) (.ctor d c ps' (nr'.append rs')) (.data d ps)
  | dataElim {Ψ Φ Γ} {d : Nat} {decl ps ps' P P' ms ms' t t' l} :
      S[d]? = some (.dataDecl decl) →
      EqTms S Ψ Φ Γ ps ps' decl.params →
      EqTm S Ψ Φ Γ P P' (.pi (.data d ps) (.univ l)) →
      EqMethods S Ψ Φ Γ d ps P decl.ctors 0 ms ms' →
      EqTm S Ψ Φ Γ t t' (.data d ps) →
      EqTm S Ψ Φ Γ (.dataElim d ps P ms t) (.dataElim d ps' P' ms' t') (.app P t)
  | dataBeta {Ψ Φ Γ} {d c : Nat} {decl cdecl ps P ms mc args T} :
      S[d]? = some (.dataDecl decl) →
      decl.ctors[c]? = some cdecl →
      ms.get? c = some mc →
      HasTy S Ψ Φ Γ (.dataElim d ps P ms (.ctor d c ps args)) T →
      EqTm S Ψ Φ Γ (.dataElim d ps P ms (.ctor d c ps args))
        (dataBetaRhs d ps P ms mc cdecl.nonRec.length args) T
  | transpData {Ψ Φ Γ d ps φ a T} : HasTy S Ψ Φ Γ (.transp (.data d ps) φ a) T →
      EqTm S Ψ Φ Γ (.transp (.data d ps) φ a) a T
  | hcompData {Ψ Φ Γ d ps φ u a T} : HasTy S Ψ Φ Γ (.hcomp (.data d ps) φ u a) T →
      EqTm S Ψ Φ Γ (.hcomp (.data d ps) φ u a) a T

/-- Equality of telescope argument lists. -/
inductive EqTms (S : Sig) : Nat → I → Ctx → TmList → TmList → List Tm → Prop
  | nil {Ψ Φ Γ} : Wf S Ψ Φ Γ → EqTms S Ψ Φ Γ .tnil .tnil []
  | cons {Ψ Φ Γ a b ts us T Δ} : EqTm S Ψ Φ Γ a b T →
      EqTms S Ψ Φ Γ ts us (instTele a Δ) →
      EqTms S Ψ Φ Γ (.tcons a ts) (.tcons b us) (T :: Δ)

/-- Equality of recursive argument lists. -/
inductive EqRecArgs (S : Sig) : Nat → I → Ctx → TmList → TmList → Nat → Tm → Prop
  | nil {Ψ Φ Γ D} : Wf S Ψ Φ Γ → EqRecArgs S Ψ Φ Γ .tnil .tnil 0 D
  | cons {Ψ Φ Γ r r' rs rs' m D} : EqTm S Ψ Φ Γ r r' D →
      EqRecArgs S Ψ Φ Γ rs rs' m D →
      EqRecArgs S Ψ Φ Γ (.tcons r rs) (.tcons r' rs') (m + 1) D

/-- Equality of eliminator method lists. -/
inductive EqMethods (S : Sig) :
    Nat → I → Ctx → Nat → TmList → Tm → List CtorDecl → Nat → TmList → TmList → Prop
  | nil {Ψ Φ Γ d ps P c} : Wf S Ψ Φ Γ → EqMethods S Ψ Φ Γ d ps P [] c .tnil .tnil
  | cons {Ψ Φ Γ d ps P cdecl rest c m m' ms ms'} :
      EqTm S Ψ Φ Γ m m' (methodType d c ps cdecl P) →
      EqMethods S Ψ Φ Γ d ps P rest (c + 1) ms ms' →
      EqMethods S Ψ Φ Γ d ps P (cdecl :: rest) c (.tcons m ms) (.tcons m' ms')

end

/-! ## Well-formedness of telescopes, declarations, and units -/

/-- A telescope `Δ` is well-formed in context `Γ` at universe level `l`. -/
inductive WfTele (S : Sig) : Ctx → List Tm → Nat → Prop
  | nil {Γ l} : Wf S 0 .one Γ → WfTele S Γ [] l
  | cons {Γ T Δ l} : HasTy S 0 .one Γ T (.univ l) → WfTele S (T :: Γ) Δ l →
      WfTele S Γ (T :: Δ) l

/-- A `DataDecl` is well-formed over signature `S`. -/
structure WfDataDecl (S : Sig) (d : DataDecl) : Prop where
  level_le : d.level ≤ maxLevel
  params_wf : WfTele S [] d.params d.level
  ctors_wf : ∀ c ∈ d.ctors, WfTele S (pushTele [] d.params) c.nonRec d.level

/-- A single declaration is well-formed over the preceding declarations `S`. -/
inductive WfDecl (S : Sig) : Decl → Prop
  | defDecl {ty lvl body op} :
      lvl ≤ maxLevel →
      HasTy S 0 .one [] ty (.univ lvl) →
      HasTy S 0 .one [] body ty →
      WfDecl S (.defDecl ty lvl body op)
  | dataDecl {d} : WfDataDecl S d → WfDecl S (.dataDecl d)

/-- A unit is well-formed if each declaration is well-formed over all preceding declarations. -/
inductive WfUnit : Sig → Prop
  | nil : WfUnit []
  | snoc {S d} : WfUnit S → WfDecl S d → WfUnit (S ++ [d])

end LyrenSoundness.F1
