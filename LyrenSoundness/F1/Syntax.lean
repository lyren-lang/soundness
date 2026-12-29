import KubusCore.Meta.Cof
import LyrenSoundness.Numbers.Forms

/-!
# F1 syntax: terms, telescopes, and declarations

The `ua`-free fragment of Lyren's dependent type theory (`F1` in `docs/roadmap.md`):
universes (`U_0 .. U_4`), dependent functions and pairs, De Morgan paths and interval
functions, systems and Kan operations (`transp`, `hcomp`), natural numbers with
normal-form arithmetic and induction, order types (`x ≤ y`) with proof terms and
refutation, `bool`, `u32`, identity types (`Id`) computing on `refl`, global definitions
(transparent or opaque), and ordinary parameterized inductive types (`data`).

Intervals and cofibrations are reused directly from `KubusCore.I`.
-/

namespace LyrenSoundness.F1

open KubusCore

/-! ## Terms and term lists -/

mutual

inductive Tm where
  /- variables, globals, universes -/
  | var (x : Nat)
  | const (k : Nat)
  | univ (l : Nat)
  /- dependent functions -/
  | pi (A B : Tm)
  | lam (A t : Tm)
  | app (f a : Tm)
  /- dependent pairs -/
  | sigma (A B : Tm)
  | pair (a b : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  /- cubical paths and interval functions -/
  | path (A a b : Tm)
  | plam (t : Tm)
  | papp (p : Tm) (r : I)
  | ipi (A : Tm)
  /- systems -/
  | split (φ : I) (t : Tm) (ψ : I) (u : Tm)
  | abort
  /- Kan operations -/
  | transp (A : Tm) (φ : I) (a : Tm)
  | hcomp (A : Tm) (φ : I) (u a : Tm)
  /- natural numbers -/
  | nat
  | natLit (n : Nat)
  | natAdd (x y : Tm)
  | natMul (x y : Tm)
  | natElim (P z s n : Tm)
  /- orders (`x ≤ y`) and their proofs -/
  | le (x y : Tm)
  | leRefl (x y : Tm)
  | leBound (x y p : Tm)
  | leAdd (p q : Tm)
  | leMul (p q : Tm)
  | leScale (n p : Tm)
  | leRefute (p A : Tm)
  /- finite base types -/
  | bool
  | btrue
  | bfalse
  | boolElim (P t f b : Tm)
  | u32
  | u32Lit (n : UInt32)
  /- identity types computing on `refl` -/
  | idTy (A a b : Tm)
  | idRefl (A a : Tm)
  | idElim (A a P d b p : Tm)
  /- ordinary inductive types -/
  | data (d : Nat) (ps : TmList)
  | ctor (d c : Nat) (ps args : TmList)
  | dataElim (d : Nat) (ps : TmList) (P : Tm) (ms : TmList) (t : Tm)
  deriving DecidableEq, Repr, Inhabited

inductive TmList where
  | tnil
  | tcons (hd : Tm) (tl : TmList)
  deriving DecidableEq, Repr, Inhabited

end

namespace TmList

def length : TmList → Nat
  | .tnil => 0
  | .tcons _ tl => tl.length + 1

def toList : TmList → List Tm
  | .tnil => []
  | .tcons hd tl => hd :: tl.toList

def ofList : List Tm → TmList
  | [] => .tnil
  | hd :: tl => .tcons hd (ofList tl)

def append : TmList → TmList → TmList
  | .tnil, ys => ys
  | .tcons hd tl, ys => .tcons hd (append tl ys)

def get? : TmList → Nat → Option Tm
  | .tnil, _ => none
  | .tcons hd _, 0 => some hd
  | .tcons _ tl, n + 1 => tl.get? n

def take : Nat → TmList → TmList
  | 0, _ => .tnil
  | _ + 1, .tnil => .tnil
  | n + 1, .tcons hd tl => .tcons hd (take n tl)

def drop : Nat → TmList → TmList
  | 0, xs => xs
  | _ + 1, .tnil => .tnil
  | n + 1, .tcons _ tl => drop n tl

def map (f : Tm → Tm) : TmList → TmList
  | .tnil => .tnil
  | .tcons hd tl => .tcons (f hd) (map f tl)

theorem toList_map (f : Tm → Tm) : ∀ xs : TmList, (xs.map f).toList = xs.toList.map f
  | .tnil => rfl
  | .tcons _ tl => by simp [map, toList, toList_map f tl]

theorem toList_ofList (xs : List Tm) : (ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, toList, ih]

theorem ofList_toList : ∀ xs : TmList, ofList xs.toList = xs
  | .tnil => rfl
  | .tcons _ tl => by simp [ofList, toList, ofList_toList tl]

theorem length_toList : ∀ xs : TmList, xs.toList.length = xs.length
  | .tnil => rfl
  | .tcons _ tl => by simp [toList, length, length_toList tl]

theorem toList_append : ∀ (xs ys : TmList), (xs.append ys).toList = xs.toList ++ ys.toList
  | .tnil, _ => rfl
  | .tcons _ tl, ys => by simp [append, toList, toList_append tl ys]

theorem get?_eq_toList : ∀ (xs : TmList) (i : Nat), xs.get? i = xs.toList[i]?
  | .tnil, _ => rfl
  | .tcons _ _, 0 => rfl
  | .tcons _ tl, i + 1 => get?_eq_toList tl i

end TmList

/-! ## Renaming and substitution -/

namespace Tm

def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

mutual

def ren (r d : Nat → Nat) : Tm → Tm
  | .var x => .var (r x)
  | .const k => .const k
  | .univ l => .univ l
  | .pi A B => .pi (A.ren r d) (B.ren (upRen r) d)
  | .lam A t => .lam (A.ren r d) (t.ren (upRen r) d)
  | .app f a => .app (f.ren r d) (a.ren r d)
  | .sigma A B => .sigma (A.ren r d) (B.ren (upRen r) d)
  | .pair a b => .pair (a.ren r d) (b.ren r d)
  | .fst p => .fst (p.ren r d)
  | .snd p => .snd (p.ren r d)
  | .path A a b => .path (A.ren r (upRen d)) (a.ren r d) (b.ren r d)
  | .plam t => .plam (t.ren r (upRen d))
  | .papp p s => .papp (p.ren r d) (s.ren d)
  | .ipi A => .ipi (A.ren r (upRen d))
  | .split φ t ψ u => .split (φ.ren d) (t.ren r d) (ψ.ren d) (u.ren r d)
  | .abort => .abort
  | .transp A φ a => .transp (A.ren r (upRen d)) (φ.ren d) (a.ren r d)
  | .hcomp A φ u a => .hcomp (A.ren r d) (φ.ren d) (u.ren r (upRen d)) (a.ren r d)
  | .nat => .nat
  | .natLit n => .natLit n
  | .natAdd x y => .natAdd (x.ren r d) (y.ren r d)
  | .natMul x y => .natMul (x.ren r d) (y.ren r d)
  | .natElim P z s n => .natElim (P.ren r d) (z.ren r d) (s.ren r d) (n.ren r d)
  | .le x y => .le (x.ren r d) (y.ren r d)
  | .leRefl x y => .leRefl (x.ren r d) (y.ren r d)
  | .leBound x y p => .leBound (x.ren r d) (y.ren r d) (p.ren r d)
  | .leAdd p q => .leAdd (p.ren r d) (q.ren r d)
  | .leMul p q => .leMul (p.ren r d) (q.ren r d)
  | .leScale n p => .leScale (n.ren r d) (p.ren r d)
  | .leRefute p A => .leRefute (p.ren r d) (A.ren r d)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolElim P t f b => .boolElim (P.ren r d) (t.ren r d) (f.ren r d) (b.ren r d)
  | .u32 => .u32
  | .u32Lit n => .u32Lit n
  | .idTy A a b => .idTy (A.ren r d) (a.ren r d) (b.ren r d)
  | .idRefl A a => .idRefl (A.ren r d) (a.ren r d)
  | .idElim A a P d' b p =>
      .idElim (A.ren r d) (a.ren r d) (P.ren r d) (d'.ren r d) (b.ren r d) (p.ren r d)
  | .data k ps => .data k (renList r d ps)
  | .ctor k c ps args => .ctor k c (renList r d ps) (renList r d args)
  | .dataElim k ps P ms t =>
      .dataElim k (renList r d ps) (P.ren r d) (renList r d ms) (t.ren r d)

def renList (r d : Nat → Nat) : TmList → TmList
  | .tnil => .tnil
  | .tcons hd tl => .tcons (hd.ren r d) (renList r d tl)

end

def shift (t : Tm) : Tm := t.ren Nat.succ id
def dshift (t : Tm) : Tm := t.ren id Nat.succ
def shiftBy (n : Nat) (t : Tm) : Tm := t.ren (· + n) id
def dshiftBy (n : Nat) (t : Tm) : Tm := t.ren id (· + n)

def up (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | n + 1 => (σ n).shift

def dup (σ : Nat → Tm) : Nat → Tm := fun n => (σ n).dshift

mutual

def subst (σ : Nat → Tm) (τ : Nat → I) : Tm → Tm
  | .var x => σ x
  | .const k => .const k
  | .univ l => .univ l
  | .pi A B => .pi (A.subst σ τ) (B.subst (up σ) τ)
  | .lam A t => .lam (A.subst σ τ) (t.subst (up σ) τ)
  | .app f a => .app (f.subst σ τ) (a.subst σ τ)
  | .sigma A B => .sigma (A.subst σ τ) (B.subst (up σ) τ)
  | .pair a b => .pair (a.subst σ τ) (b.subst σ τ)
  | .fst p => .fst (p.subst σ τ)
  | .snd p => .snd (p.subst σ τ)
  | .path A a b => .path (A.subst (dup σ) (I.up τ)) (a.subst σ τ) (b.subst σ τ)
  | .plam t => .plam (t.subst (dup σ) (I.up τ))
  | .papp p s => .papp (p.subst σ τ) (s.subst τ)
  | .ipi A => .ipi (A.subst (dup σ) (I.up τ))
  | .split φ t ψ u => .split (φ.subst τ) (t.subst σ τ) (ψ.subst τ) (u.subst σ τ)
  | .abort => .abort
  | .transp A φ a => .transp (A.subst (dup σ) (I.up τ)) (φ.subst τ) (a.subst σ τ)
  | .hcomp A φ u a => .hcomp (A.subst σ τ) (φ.subst τ) (u.subst (dup σ) (I.up τ)) (a.subst σ τ)
  | .nat => .nat
  | .natLit n => .natLit n
  | .natAdd x y => .natAdd (x.subst σ τ) (y.subst σ τ)
  | .natMul x y => .natMul (x.subst σ τ) (y.subst σ τ)
  | .natElim P z s n => .natElim (P.subst σ τ) (z.subst σ τ) (s.subst σ τ) (n.subst σ τ)
  | .le x y => .le (x.subst σ τ) (y.subst σ τ)
  | .leRefl x y => .leRefl (x.subst σ τ) (y.subst σ τ)
  | .leBound x y p => .leBound (x.subst σ τ) (y.subst σ τ) (p.subst σ τ)
  | .leAdd p q => .leAdd (p.subst σ τ) (q.subst σ τ)
  | .leMul p q => .leMul (p.subst σ τ) (q.subst σ τ)
  | .leScale n p => .leScale (n.subst σ τ) (p.subst σ τ)
  | .leRefute p A => .leRefute (p.subst σ τ) (A.subst σ τ)
  | .bool => .bool
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolElim P t f b => .boolElim (P.subst σ τ) (t.subst σ τ) (f.subst σ τ) (b.subst σ τ)
  | .u32 => .u32
  | .u32Lit n => .u32Lit n
  | .idTy A a b => .idTy (A.subst σ τ) (a.subst σ τ) (b.subst σ τ)
  | .idRefl A a => .idRefl (A.subst σ τ) (a.subst σ τ)
  | .idElim A a P d' b p =>
      .idElim (A.subst σ τ) (a.subst σ τ) (P.subst σ τ) (d'.subst σ τ) (b.subst σ τ) (p.subst σ τ)
  | .data k ps => .data k (substList σ τ ps)
  | .ctor k c ps args => .ctor k c (substList σ τ ps) (substList σ τ args)
  | .dataElim k ps P ms t =>
      .dataElim k (substList σ τ ps) (P.subst σ τ) (substList σ τ ms) (t.subst σ τ)

def substList (σ : Nat → Tm) (τ : Nat → I) : TmList → TmList
  | .tnil => .tnil
  | .tcons hd tl => .tcons (hd.subst σ τ) (substList σ τ tl)

end

def inst0 (s : Tm) : Nat → Tm
  | 0 => s
  | n + 1 => .var n

def inst (t s : Tm) : Tm := t.subst (inst0 s) I.var
def dinst (t : Tm) (r : I) : Tm := t.subst Tm.var (I.inst0 r)
def dset (t : Tm) (i : Nat) (r : I) : Tm :=
  t.subst Tm.var (fun j => if j == i then r else .var j)

def dsubst (t : Tm) (τ : Nat → I) : Tm := t.subst Tm.var τ

def bind2 (r : I) : Nat → I
  | 0 => r
  | n + 1 => .var (n + 2)

/-! ## CHM Kan operations on F1 terms -/

/-- `comp (i. C) [ψ ↦ i. u] u0` -/
def comp (C : Tm) (ψ : I) (u u0 : Tm) : Tm :=
  .hcomp (C.dinst .one) ψ
    (.transp (C.dsubst (bind2 (.or (.var 1) (.var 0)))) (.var 0) u)
    (.transp C .zero u0)

/-- The filler `hfill A [φ ↦ i. u] u0` at interval variable 0. -/
def hfill (A : Tm) (φ : I) (u u0 : Tm) : Tm :=
  .hcomp A.dshift (.or φ.shift (.neg (.var 0)))
    (.split φ.shift.shift (u.dsubst (bind2 (.and (.var 1) (.var 0)))) (.neg (.var 1)) u0.dshift.dshift)
    u0.dshift

/-- The transport filler at interval variable 0: `transp (j. A(i ∧ j)) (φ ∨ i = 0) a`. -/
def transpFill (A : Tm) (φ : I) (a : Tm) : Tm :=
  .transp (A.dsubst (bind2 (.and (.var 1) (.var 0)))) (.or φ.shift (.neg (.var 0))) a.dshift

/-- `transp (i. Π (x : A), B) φ u0`. -/
def transpPi (A B : Tm) (φ : I) (u0 : Tm) : Tm :=
  let w := .transp (A.shift.dsubst (bind2 (.or (.var 1) (.neg (.var 0))))) (.or φ.shift (.var 0)) (.var 0)
  let w0 := .transp (A.shift.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)) φ (.var 0)
  .lam (A.dinst .one) (.transp (B.subst (fun | 0 => w | n + 1 => .var (n + 1)) I.var) φ (.app u0.shift w0))

/-- `transp (i. Σ (x : A), B) φ u0`. -/
def transpSigma (A B : Tm) (φ : I) (u0 : Tm) : Tm :=
  let a := transpFill A φ (.fst u0)
  .pair (.transp A φ (.fst u0)) (.transp (B.subst (fun | 0 => a | n + 1 => .var n) I.var) φ (.snd u0))

/-- `transp (i. PathP (j. A) a b) φ p0`. -/
def transpPath (A a b : Tm) (φ : I) (p0 : Tm) : Tm :=
  let C := A.dsubst fun | 0 => .var 1 | 1 => .var 0 | n + 2 => .var (n + 2)
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sys := .split φ.shift.shift (.papp p0.dshift.dshift (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (.split (.neg (.var 1)) (a.dsubst ins1) (.var 1) (b.dsubst ins1))
  .plam (comp C (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sys (.papp p0.dshift (.var 0)))

/-- `transp (i. (j : I) → A) φ u0`. -/
def transpIPi (A : Tm) (φ : I) (u0 : Tm) : Tm :=
  .plam (.transp (A.dsubst fun | 0 => .var 1 | 1 => .var 0 | n + 2 => .var (n + 2)) φ.shift
    (.papp u0.dshift (.var 0)))

/-- `hcomp ((j : I) → A) [φ ↦ u] u0`. -/
def hcompIPi (A : Tm) (φ : I) (u u0 : Tm) : Tm :=
  .plam (.hcomp A φ.shift (.papp (u.dsubst fun | 0 => .var 0 | n + 1 => .var (n + 2)) (.var 1))
    (.papp u0.dshift (.var 0)))

/-- `hcomp (Π (x : A), B) [φ ↦ u] u0`. -/
def hcompPi (A B : Tm) (φ : I) (u u0 : Tm) : Tm :=
  .lam A (.hcomp B φ (.app u.shift (.var 0)) (.app u0.shift (.var 0)))

/-- `hcomp (Σ (x : A), B) [φ ↦ u] u0`. -/
def hcompSigma (A B : Tm) (φ : I) (u u0 : Tm) : Tm :=
  let f := hfill A φ (.fst u) (.fst u0)
  .pair (.hcomp A φ (.fst u) (.fst u0))
    (comp (B.dshift.subst (fun | 0 => f | n + 1 => .var n) I.var) φ (.snd u) (.snd u0))

/-- `hcomp (PathP (j. A) a b) [φ ↦ u] p0`. -/
def hcompPath (A a b : Tm) (φ : I) (u p0 : Tm) : Tm :=
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sys := .split φ.shift.shift (.papp (u.dsubst ins1) (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (.split (.neg (.var 1)) a.dshift.dshift (.var 1) b.dshift.dshift)
  .plam (.hcomp A (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sys (.papp p0.dshift (.var 0)))

/-- Apply a term `f` to a list of arguments `args`. -/
def apps : Tm → TmList → Tm
  | f, .tnil => f
  | f, .tcons a args => apps (.app f a) args

/-- Apply a term `f` to a `List Tm`. -/
def appsList (f : Tm) (args : List Tm) : Tm :=
  args.foldl .app f

/-- Apply `s` `k` times to `acc` starting at `base`: `s (base + k - 1) (... (s base acc))`. -/
def natClimb (s : Tm) : Nat → Tm → Tm → Tm
  | 0, _, acc => acc
  | k + 1, base, acc => natClimb s k (.natAdd base (.natLit 1)) (.app (.app s base) acc)

/-! ## Bridge to `LyrenSoundness.Numbers.Forms` -/

/-- Decompose a term of type `nat` into a `Num Tm` (sum/product tree of literals and atoms). -/
def toNum : Tm → Num Tm
  | .natLit n => .lit n
  | .natAdd x y => .add (toNum x) (toNum y)
  | .natMul x y => .mul (toNum x) (toNum y)
  | t => .atom t

/-- Collect the list of atom subterms occurring in a `Num Tm`. -/
def numAtoms : Num Tm → List Tm
  | .lit _ => []
  | .atom a => [a]
  | .add x y => numAtoms x ++ numAtoms y
  | .mul x y => numAtoms x ++ numAtoms y

/-- Reify a `Product Tm` back into a `Tm`. -/
def fromProduct : Product Tm → Tm
  | [] => .natLit 1
  | [a] => a
  | a :: p => .natMul a (fromProduct p)

/-- Reify a `Sum Tm` back into a `Tm`. -/
def fromSum : Sum Tm → Tm
  | [] => .natLit 0
  | (p, n) :: s =>
      let term := match p with
        | [] => .natLit n
        | _ => .natMul (.natLit n) (fromProduct p)
      match s with
      | [] => term
      | _ => .natAdd term (fromSum s)

/-! ## Head tags for no-confusion of type formers -/

def headTag : Tm → Option Nat
  | .univ l => some l
  | .pi _ _ => some 10
  | .sigma _ _ => some 11
  | .path _ _ _ => some 12
  | .ipi _ => some 13
  | .nat => some 14
  | .le _ _ => some 15
  | .bool => some 16
  | .u32 => some 17
  | .idTy _ _ _ => some 18
  | .data d _ => some (20 + d)
  | _ => none

def headClash (X Y : Tm) : Bool :=
  match X.headTag, Y.headTag with
  | some a, some b => a != b
  | _, _ => false

end Tm

/-! ## Contexts, telescopes, and declarations -/

/-- A typing context: `Γ[0]` is the type of `var 0` (shifted by 1 when looked up). -/
abbrev Ctx := List Tm

namespace Ctx

def dshift (Γ : Ctx) : Ctx := Γ.map Tm.dshift

def lookup : Ctx → Nat → Option Tm
  | [], _ => none
  | A :: _, 0 => some A.shift
  | _ :: Γ, n + 1 => (lookup Γ n).map Tm.shift

end Ctx

/-- Cofibration conjunction `Φ ∧ φ` (simplifying `1 ∧ φ = φ`). -/
def cof (Φ φ : I) : I := match Φ with | .one => φ | _ => .and Φ φ

/-- Substitute `σ` through a telescope `Δ = [T_0, T_1, ...]`. -/
def substTele (σ : Nat → Tm) (τ : Nat → I) : List Tm → List Tm
  | [] => []
  | T :: Δ => T.subst σ τ :: substTele (Tm.up σ) τ Δ

/-- Rename a telescope. -/
def renTele (r d : Nat → Nat) : List Tm → List Tm
  | [] => []
  | T :: Δ => T.ren r d :: renTele (Tm.upRen r) d Δ

/-- Simultaneous substitution for a telescope `[a_0, ..., a_{k-1}]` where `var 0` is `a_{k-1}`
    and `var (k - 1)` is `a_0` (matching `pushTele Γ params`). -/
def teleSubAux (revPs : List Tm) (k : Nat) (n : Nat) : Tm :=
  match revPs[n]? with
  | some a => a
  | none => .var (n - k)

def teleSub (ps : TmList) : Nat → Tm :=
  teleSubAux ps.toList.reverse ps.length

/-- Instantiate a constructor's `nonRec` telescope (scoped in `pushTele [] params`)
    with parameter arguments `ps`. -/
def instParams (ps : TmList) (Δ : List Tm) : List Tm :=
  substTele (teleSub ps) I.var Δ

/-- Instantiate the head binder of a telescope with `a`. -/
def instTele (a : Tm) (Δ : List Tm) : List Tm :=
  substTele (Tm.inst0 a) I.var Δ

/-- Extend a context by a telescope `[T_0, T_1, ...]`. -/
def pushTele (Γ : Ctx) : List Tm → Ctx
  | [] => Γ
  | T :: Δ => pushTele (T :: Γ) Δ

/-- Constructor declaration for an ordinary inductive type:
    `nonRec` is a telescope of non-recursive argument types (in context `params`),
    followed by `numRec` recursive arguments of type `data d params`. -/
structure CtorDecl where
  nonRec : List Tm
  numRec : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Ordinary (0-dimensional) parameterized inductive type declaration. -/
structure DataDecl where
  level : Nat
  params : List Tm
  ctors : List CtorDecl
  deriving DecidableEq, Repr, Inhabited

/-- A single declaration in an F1 unit. -/
inductive Decl where
  /-- A global definition `const k : ty := body` (opaque definitions do not unfold). -/
  | defDecl (ty : Tm) (lvl : Nat) (body : Tm) (isOpaque : Bool := false)
  /-- An ordinary parameterized inductive type. -/
  | dataDecl (d : DataDecl)
  deriving DecidableEq, Repr, Inhabited

/-- A unit (signature): an ordered list of declarations.
    Declaration `k` may refer only to strictly earlier declarations `0 .. k-1`. -/
abbrev Sig := List Decl

/-! ## Method types for inductive elimination -/

/-- Wrap `Δ = [T_0, ..., T_{k-1}]` as nested `Π`s around `body`. -/
def piTele : List Tm → Tm → Tm
  | [], body => body
  | T :: Δ, body => .pi T (piTele Δ body)

/-- Wrap `m` copies of `D` (shifted under each binder) as nested `Π`s around `body`. -/
def piRecArgs : Nat → Tm → Tm → Tm
  | 0, _, body => body
  | m + 1, D, body => .pi D (piRecArgs m D.shift body)

/-- Wrap `m` induction-hypothesis `Π`s: for `j = 0 .. m-1`, `P r_j` where `r_j` sits
    at de Bruijn index `m - 1 - j + j = ...` — specifically, at step `i` remaining (`m` down to `1`),
    we have added `m - i` IH binders so the recursive argument `r_{m - i}` is at `var (m - 1)`! -/
def piRecIHs (m : Nat) : Nat → Tm → Tm → Tm
  | 0, _, body => body
  | k + 1, P, body =>
      -- At this point, `m - (k + 1)` IH binders have been added on top of the `m` rec-arg binders.
      -- Rec arg `0` is at `m - 1 + (m - k - 1)`... wait:
      -- Easier: pass the exact de Bruijn index of the next rec arg!
      -- Let's use `piRecIHsFrom` below.
      .pi (.app P (.var (m - 1))) (piRecIHs m k P.shift body)

/-- Wrap `k` induction-hypothesis `Π`s for recursive arguments located at de Bruijn indices
    `idx, idx - 1, ..., idx - k + 1` BEFORE adding IH binders.
    Wait: after adding 1 IH binder, ALL previous indices shift up by +1, while the next
    rec arg was at `idx - 1`, so after shifting it is STILL at `idx`!!
    Let's verify:
    Suppose rec args `[r_0, r_1]` are in context as `[r_1 (var 0), r_0 (var 1)]` (so `r_0` is at `var 1`, `r_1` is at `var 0`).
    1st IH binder (`k = 2`, `idx = 1`): `P (var 1)` = `P r_0`. Now context is `[ih_0 (var 0), r_1 (var 1), r_0 (var 2)]`.
    2nd IH binder (`k = 1`, `idx = 1`): `P.shift (var 1)` = `P r_1`! Now context is `[ih_1 (var 0), ih_0 (var 1), r_1 (var 2), r_0 (var 3)]`!
    YES! The index `m - 1` is invariant at EVERY step! -/
theorem piRecIHs_check :
    piRecIHs 2 2 (.var 10) (.var 20) =
      .pi (.app (.var 10) (.var 1)) (.pi (.app (.var 11) (.var 1)) (.var 20)) := rfl

/-- Variables `[var (n - 1), var (n - 2), ..., var 0]` as a `TmList`. -/
def varListRev (offset : Nat) : Nat → TmList
  | 0 => .tnil
  | k + 1 => .tcons (.var (offset + k)) (varListRev offset k)

/-- Build the method type for constructor `c` of `data d ps` with motive `P : data d ps → U_l`:
    `Π (nr_0 : T_0) ... (nr_{q-1} : T_{q-1}),`
    `Π (r_0 : D) ... (r_{m-1} : D),`
    `Π (ih_0 : P r_0) ... (ih_{m-1} : P r_{m-1}),`
    `P (ctor d c ps [nr_0, ..., nr_{q-1}, r_0, ..., r_{m-1}])`. -/
def methodType (d c : Nat) (ps : TmList) (ctor : CtorDecl) (P : Tm) : Tm :=
  let nonRec' := instParams ps ctor.nonRec
  let q := nonRec'.length
  let m := ctor.numRec
  let D_q := Tm.data d (Tm.renList (· + q) id ps)
  let P_qm := P.shiftBy (q + m)
  let total := q + m + m
  let ps_all := Tm.renList (· + total) id ps
  let P_all := P.shiftBy total
  let args := varListRev m (q + m)
  let target := Tm.ctor d c ps_all args
  piTele nonRec' (piRecArgs m D_q (piRecIHs m m P_qm (.app P_all target)))

/-- The beta reduct of `dataElim d ps P ms (ctor d c ps args)` when method `c` is `mc`
    and constructor `c` has `q` non-recursive arguments. -/
def dataBetaRhs (d : Nat) (ps : TmList) (P : Tm) (ms : TmList) (mc : Tm) (q : Nat) (args : TmList) : Tm :=
  let recArgs := args.drop q
  let ihArgs := recArgs.map (Tm.dataElim d ps P ms)
  Tm.apps mc (args.append ihArgs)

/-- The empty inductive type declaration (0 parameters, 0 constructors). -/
def emptyDataDecl : DataDecl := { level := 0, params := [], ctors := [] }

end LyrenSoundness.F1
