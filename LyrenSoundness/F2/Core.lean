import LyrenSoundness.Base

/-!
# F2: Full cubical core with `ua`/Glue, HITs, and Lyren's built-in types

Builds on Kubus (`KubusCore`, whose cubical sets model is verified in `audit/`) by
defining a verified F2 prelude (`f2Prelude`) containing:
- `Empty` (index 0), `Unit` (index 1), `Bool` (index 2), `Nat` (index 3)
- `natAdd` (index 4), `natMul` (index 5), `le : Nat → Nat → U₀` (index 6)
- `idEquiv` (index 7) and univalence `ua : (A B : U₀) → Equiv A B → Path U₀ A B` via `Glue` (index 8)
- Higher inductive types: circle `S1` (index 9), suspension `Susp` (index 10),
  propositional truncation `Trunc` (index 11), and 2-dimensional `Torus` (index 12)
- `U32` (index 13), distinct discrete type for `u32` numerals

The headline theorem of this module (`le10_to_all`) shows that in *any* well-formed F2
signature `S` extending `f2Prelude`, a closed proof of `1 ≤ 0` (`le 1 0`) converts to an
element of `Empty` and hence yields a closed term of `(A : U₀) → A`. Combined with Kubus's
cubical sets model in `audit/Audit/F2Sound.lean`, this gives consistency (`¬ HasTy S 0 .one [] t le10`)
for every F2 unit accepted by `F2.checkUnit`.
-/

namespace LyrenSoundness.F2

open KubusCore

/-! ## Indices and smart constructors for the F2 prelude -/

abbrev emptyIdx : Nat := 0
abbrev unitIdx : Nat := 1
abbrev boolIdx : Nat := 2
abbrev natIdx : Nat := 3
abbrev addIdx : Nat := 4
abbrev mulIdx : Nat := 5
abbrev leIdx : Nat := 6
abbrev idEquivIdx : Nat := 7
abbrev uaIdx : Nat := 8
abbrev s1Idx : Nat := 9
abbrev suspIdx : Nat := 10
abbrev truncIdx : Nat := 11
abbrev torusIdx : Nat := 12
abbrev u32Idx : Nat := 13

def EmptyTy : Tm := .data emptyIdx .tnil
def UnitTy : Tm := .data unitIdx .tnil
def BoolTy : Tm := .data boolIdx .tnil
def NatTy : Tm := .data natIdx .tnil
def U32Ty : Tm := .data u32Idx .tnil

def unitVal : Tm := .con unitIdx 0 .tnil .tnil []
def bfalse : Tm := .con boolIdx 0 .tnil .tnil []
def btrue : Tm := .con boolIdx 1 .tnil .tnil []
def nzero : Tm := .con natIdx 0 .tnil .tnil []
def nsucc (n : Tm) : Tm := .con natIdx 1 .tnil (.tcons n .tnil) []
def u32Zero : Tm := .con u32Idx 0 .tnil .tnil []
def u32Succ (n : Tm) : Tm := .con u32Idx 1 .tnil (.tcons n .tnil) []

def natLit : Nat → Tm
  | 0 => nzero
  | n + 1 => nsucc (natLit n)

def u32Lit : Nat → Tm
  | 0 => u32Zero
  | n + 1 => u32Succ (u32Lit n)

def leApp (x y : Tm) : Tm := .app (.app (.const leIdx) x) y

/-- The false order `1 ≤ 0` in F2. -/
def le10 : Tm := leApp (natLit 1) (natLit 0)

/-! ## F2 prelude declarations -/

def unitDecl : DataDecl :=
  { level := 0, params := [], ctors := [{ args := [], dims := 0, bnd := [] }] }

def boolDecl : DataDecl :=
  { level := 0, params := [], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [], dims := 0, bnd := [] }
    ] }

def natDecl : DataDecl :=
  { level := 0, params := [], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [.recur], dims := 0, bnd := [] }
    ] }

def addTy : Tm := .arrow NatTy (.arrow NatTy NatTy)

def addBody : Tm :=
  .lam NatTy
    (.elim natIdx .tnil (.arrow NatTy NatTy)
      (.tcons (.lam NatTy (.var 0))
        (.tcons (.lam NatTy (.lam (.arrow NatTy NatTy) (.lam NatTy (nsucc (.app (.var 1) (.var 0))))))
          .tnil))
      (.var 0))

def mulTy : Tm := .arrow NatTy (.arrow NatTy NatTy)

def mulBody : Tm :=
  .lam NatTy
    (.elim natIdx .tnil (.arrow NatTy NatTy)
      (.tcons (.lam NatTy nzero)
        (.tcons (.lam NatTy (.lam (.arrow NatTy NatTy)
          (.lam NatTy (.app (.app (.const addIdx) (.var 0)) (.app (.var 1) (.var 0))))))
          .tnil))
      (.var 0))

def leTy : Tm := .arrow NatTy (.arrow NatTy (.univ 0))

/-- `le 0 _ = Unit`, `le (S x) 0 = Empty`, `le (S x) (S y) = le x y`. -/
def leStepBranch : Tm :=
  .lam NatTy (.lam (.arrow NatTy (.univ 0))
    (.lam NatTy
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
        (.var 0))))

def leBody : Tm :=
  .lam NatTy
    (.elim natIdx .tnil (.arrow NatTy (.univ 0))
      (.tcons (.lam NatTy UnitTy) (.tcons leStepBranch .tnil))
      (.var 0))

def idEquivTy : Tm := .pi (.univ 0) (Tm.equiv (.var 0) (.var 0))

def idEquivBody : Tm :=
  .lam (.univ 0)
    (.pair (.lam (.var 0) (.var 0)) (Tm.idIsEquiv (.var 0) (.lam (.var 0) (.var 0))))

def uaTy : Tm :=
  .pi (.univ 0) (.pi (.univ 0) (.pi (Tm.equiv (.var 1) (.var 0))
    (Tm.pathC (.univ 0) (.var 2) (.var 1))))

def uaBody : Tm :=
  .lam (.univ 0) (.lam (.univ 0) (.lam (Tm.equiv (.var 1) (.var 0))
    (.plam (.glue (.var 1) (.or (.neg (.var 0)) (.var 0))
      (.split (.neg (.var 0)) (.var 2) (.var 0) (.var 1))
      (.split (.neg (.var 0)) (.var 0) (.var 0) (.app (.const idEquivIdx) (.var 1)))))))

/-- Circle `S¹`: `base`, `loop (i : I) [i = 0 ↦ base, i = 1 ↦ base]`. -/
def s1Decl : DataDecl :=
  let base := Tm.con s1Idx 0 .tnil .tnil []
  { level := 0, params := [], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [], dims := 1, bnd := [(.neg (.var 0), base), (.var 0, base)] }
    ] }

/-- Suspension `Susp (A : U₀)`: `north`, `south`, `merid (a : A) (i : I) [0 ↦ north, 1 ↦ south]`. -/
def suspDecl : DataDecl :=
  let north1 := Tm.con suspIdx 0 (.tcons (.var 1) .tnil) .tnil []
  let south1 := Tm.con suspIdx 1 (.tcons (.var 1) .tnil) .tnil []
  { level := 0, params := [.univ 0], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [], dims := 0, bnd := [] },
      { args := [.point (.var 0)], dims := 1,
        bnd := [(.neg (.var 0), north1), (.var 0, south1)] }
    ] }

/-- Propositional truncation `Trunc (A : U₀)`: `inc (a : A)`, `squash (x y : Trunc A) (i : I) [0 ↦ x, 1 ↦ y]`. -/
def truncDecl : DataDecl :=
  { level := 0, params := [.univ 0], ctors := [
      { args := [.point (.var 0)], dims := 0, bnd := [] },
      { args := [.recur, .recur], dims := 1,
        bnd := [(.neg (.var 0), .var 1), (.var 0, .var 0)] }
    ] }

/-- 2-dimensional Torus `T²`: `pt`, `l1`, `l2`, `surf (i j : I)`. -/
def torusDecl : DataDecl :=
  let pt := Tm.con torusIdx 0 .tnil .tnil []
  let l1 (r : I) := Tm.con torusIdx 1 .tnil .tnil [r]
  let l2 (r : I) := Tm.con torusIdx 2 .tnil .tnil [r]
  { level := 0, params := [], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [], dims := 1, bnd := [(.neg (.var 0), pt), (.var 0, pt)] },
      { args := [], dims := 1, bnd := [(.neg (.var 0), pt), (.var 0, pt)] },
      { args := [], dims := 2, bnd := [
          (.neg (.var 1), l2 (.var 0)),
          (.var 1, l2 (.var 0)),
          (.neg (.var 0), l1 (.var 1)),
          (.var 0, l1 (.var 1))
        ] }
    ] }

def u32Decl : DataDecl :=
  { level := 0, params := [], ctors := [
      { args := [], dims := 0, bnd := [] },
      { args := [.recur], dims := 0, bnd := [] }
    ] }

/-- The complete F2 prelude signature (14 entries). -/
def f2Prelude : Sig :=
  [ .data Base.emptySum,         -- 0: Empty
    .data unitDecl,              -- 1: Unit
    .data boolDecl,              -- 2: Bool
    .data natDecl,               -- 3: Nat
    .defn addBody addTy,         -- 4: natAdd
    .defn mulBody mulTy,         -- 5: natMul
    .defn leBody leTy,           -- 6: le
    .defn idEquivBody idEquivTy, -- 7: idEquiv
    .defn uaBody uaTy,           -- 8: ua
    .data s1Decl,                -- 9: S1
    .data suspDecl,              -- 10: Susp
    .data truncDecl,             -- 11: Trunc
    .data torusDecl,             -- 12: Torus
    .data u32Decl                -- 13: U32
  ]

/-! ## Verified F2 checker -/

/-- Check an F2 user unit (entries extending `f2Prelude`), returning a Lean proof
    `PLift (WfSig (f2Prelude ++ decls))` whenever accepted. -/
def checkUnit (decls : List Entry) : Except String (PLift (WfSig (f2Prelude ++ decls))) :=
  Kernel.checkSig (f2Prelude ++ decls)

theorem checkUnit_sound {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) : WfSig (f2Prelude ++ decls) :=
  Kernel.checkSig_sound ok

/-- Convenience Boolean wrapper (mirrors `Base.accepts`). -/
def accepts (decls : List Entry) : Bool := (checkUnit decls).toBool

/-! ## Reduction of `1 ≤ 0` to `Empty` in any extension of `f2Prelude` -/

private theorem lookup_of_prefix {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {k : Nat} (hk : k < f2Prelude.length) : S[k]? = f2Prelude[k]? := by
  have h1 : (S.take f2Prelude.length)[k]? = S[k]? := List.getElem?_take_of_lt hk
  rw [← h1, hExt]

private theorem wf_nil {S : Sig} : Wf S 0 .one [] := .nil trivial

/-- Helper: `le (succ zero) zero` is definitionally equal to `Empty` in any well-formed
    signature extending `f2Prelude`. -/
theorem le10_eq_empty {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    EqTm S 0 .one [] le10 EmptyTy (.univ 0) := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) :=
    lookup_of_prefix hExt (by decide)
  have hUnitDecl : S[unitIdx]? = some (.data unitDecl) :=
    lookup_of_prefix hExt (by decide)
  have hNatDecl : S[natIdx]? = some (.data natDecl) :=
    lookup_of_prefix hExt (by decide)
  have hLeDecl : S[leIdx]? = some (.defn leBody leTy) :=
    lookup_of_prefix hExt (by decide)
  -- Basic types
  have hEmptyTy : HasTy S 0 .one [] EmptyTy (.univ 0) :=
    .data hEmptyDecl (by decide) (.nil wf_nil)
  have hUnitTy : HasTy S 0 .one [] UnitTy (.univ 0) :=
    .data hUnitDecl (by decide) (.nil wf_nil)
  have hNatTy : HasTy S 0 .one [] NatTy (.univ 0) :=
    .data hNatDecl (by decide) (.nil wf_nil)
  have hZero : HasTy S 0 .one [] nzero NatTy :=
    .con hNatDecl (c := 0) rfl rfl hNatTy (.nil wf_nil) rfl (by simp)
  have hOne : HasTy S 0 .one [] (natLit 1) NatTy :=
    .con hNatDecl (c := 1) rfl rfl hNatTy
      (.cons hZero (.nil wf_nil)) rfl (by simp)
  -- `const leIdx : Nat → Nat → U₀` and `const leIdx ≡ leBody`
  have hConstLe : HasTy S 0 .one [] (.const leIdx) leTy :=
    .const wf_nil hLeDecl
  have hDeltaLe : EqTm S 0 .one [] (.const leIdx) leBody leTy :=
    .delta hConstLe hLeDecl
  have hLe1Eq : EqTm S 0 .one [] (.app (.const leIdx) (natLit 1))
      (.app leBody (natLit 1)) (.arrow NatTy (.univ 0)) :=
    .app hDeltaLe (.refl hOne)
  have hLe10Eq1 : EqTm S 0 .one [] le10 (.app (.app leBody (natLit 1)) nzero) (.univ 0) :=
    .app hLe1Eq (.refl hZero)
  -- Extract `HasTy S 0 .one [] leBody leTy` from `hWf` (via `eqR hDeltaLe`)
  have hLeBodyTy : HasTy S 0 .one [] leBody leTy := .eqR hDeltaLe
  have hAppLeBody1 : HasTy S 0 .one [] (.app leBody (natLit 1)) (.arrow NatTy (.univ 0)) :=
    .app hLeBodyTy hOne
  -- β-reduce `leBody (succ zero)` → `elim natIdx ... (succ zero)`
  let elim1 : Tm :=
    .elim natIdx .tnil (.arrow NatTy (.univ 0))
      (.tcons (.lam NatTy UnitTy) (.tcons leStepBranch .tnil)) (natLit 1)
  have hBeta1 : EqTm S 0 .one [] (.app leBody (natLit 1)) elim1 (.arrow NatTy (.univ 0)) :=
    .piBeta hAppLeBody1
  have hLe10Eq2 : EqTm S 0 .one [] (.app (.app leBody (natLit 1)) nzero)
      (.app elim1 nzero) (.univ 0) :=
    .app hBeta1 (.refl hZero)
  -- Reduce `elim1` on `succ zero`: `leStepBranch zero (elim0)`
  let elim0 : Tm :=
    .elim natIdx .tnil (.arrow NatTy (.univ 0))
      (.tcons (.lam NatTy UnitTy) (.tcons leStepBranch .tnil)) nzero
  have hElim1Ty : HasTy S 0 .one [] elim1 (.arrow NatTy (.univ 0)) := .eqR hBeta1
  have hElim1Red : EqTm S 0 .one [] elim1
      (.app (.app leStepBranch nzero) elim0) (.arrow NatTy (.univ 0)) :=
    .elimCon hNatDecl (c := 1) rfl rfl rfl rfl rfl (.cons hZero (.nil wf_nil)) hElim1Ty
  have hLe10Eq3 : EqTm S 0 .one [] (.app elim1 nzero)
      (.app (.app (.app leStepBranch nzero) elim0) nzero) (.univ 0) :=
    .app hElim1Red (.refl hZero)
  -- β-reduce the 3 applications to `leStepBranch`
  have hStepApp1 : HasTy S 0 .one [] (.app (.app leStepBranch nzero) elim0)
      (.arrow NatTy (.univ 0)) := .eqR hElim1Red
  have hStepApp2 : HasTy S 0 .one [] (.app (.app (.app leStepBranch nzero) elim0) nzero)
      (.univ 0) := .app hStepApp1 hZero
  -- Step 1: `(λ x. λ ih. λ y. ...) 0`
  have hStepBody1Ty : HasTy S 0 .one [] (.app leStepBranch nzero)
      (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) := by
    have hElim0Ty : HasTy S 0 .one [] elim0 (.arrow NatTy (.univ 0)) := by
      -- Derived from `hLeBodyTy` via `piBeta` at `zero`
      have h0 : HasTy S 0 .one [] (.app leBody nzero) (.arrow NatTy (.univ 0)) :=
        .app hLeBodyTy hZero
      exact .eqR (.piBeta h0)
    -- `leStepBranch` is a lam whose app to `nzero` is the function in `hStepApp1`
    have hStepLam : HasTy S 0 .one [] leStepBranch
        (.arrow NatTy (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0)))) := by
      -- Obtain directly by typing `leStepBranch` from `hNatTy`, `hEmptyTy`, `hWf`
      have hW1 : Wf S 0 .one [NatTy] := .cons hNatTy
      have hNat1 : HasTy S 0 .one [NatTy] NatTy (.univ 0) := .wk hNatTy hNatTy
      have hU0_1 : HasTy S 0 .one [NatTy] (.univ 0) (.univ 1) := .univ (by decide) hW1
      have hArrNatU0_1 : HasTy S 0 .one [NatTy] (.arrow NatTy (.univ 0)) (.univ 1) :=
        .pi (.cumul (by decide) hNat1) (.univ (by decide) (.cons hNat1))
      have hArrNatU0_0 : HasTy S 0 .one [] (.arrow NatTy (.univ 0)) (.univ 1) :=
        .pi (.cumul (by decide) hNatTy) (.univ (by decide) hW1)
      have hW2 : Wf S 0 .one [.arrow NatTy (.univ 0), NatTy] := .cons hArrNatU0_1
      have hNat2 : HasTy S 0 .one [.arrow NatTy (.univ 0), NatTy] NatTy (.univ 0) :=
        .wk hArrNatU0_1 hNat1
      have hW3 : Wf S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hNat2
      have hNat3 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] NatTy (.univ 0) :=
        .wk hNat2 hNat2
      have hEmpty3 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] EmptyTy (.univ 0) :=
        .data hEmptyDecl (by decide) (.nil hW3)
      have hVarY : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] (.var 0) NatTy :=
        .var hW3 rfl
      have hMotive : HasTy S 0 .one (NatTy :: [NatTy, .arrow NatTy (.univ 0), NatTy]) (.univ 0) (.univ 1) :=
        .univ (by decide) (.cons hNat3)
      -- Branch 1 for inner elim: `λ y' ih_y. ih y'`
      have hW4 : Wf S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hNat3
      have hU0_4 : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] (.univ 0) (.univ 1) :=
        .univ (by decide) hW4
      have hW5 : Wf S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hU0_4
      have hVarIh5 : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
          (.var 3) (.arrow NatTy (.univ 0)) := .var hW5 rfl
      have hVarY'5 : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
          (.var 1) NatTy := .var hW5 rfl
      have hAppIhY' : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
          (.app (.var 3) (.var 1)) (.univ 0) := .app hVarIh5 hVarY'5
      have hPiU0U0 : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
          (.arrow (.univ 0) (.univ 0)) (.univ 1) :=
        .pi hU0_4 (.univ (by decide) hW5)
      have hLamIhY : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
          (.lam (.univ 0) (.app (.var 3) (.var 1))) (.arrow (.univ 0) (.univ 0)) :=
        .lam hPiU0U0 hAppIhY'
      have hPiBranch1 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
          (.arrow NatTy (.arrow (.univ 0) (.univ 0))) (.univ 1) :=
        .pi (.cumul (by decide) hNat3) hPiU0U0
      have hBranch1 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
          (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1))))
          (.arrow NatTy (.arrow (.univ 0) (.univ 0))) :=
        .lam hPiBranch1 hLamIhY
      have hInnerElim : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0)) (.univ 0) :=
        .elim hNatDecl rfl hNat3 hMotive rfl rfl
          (fun c C b hc hb => by
            match c with
            | 0 =>
              simp [natDecl] at hc; subst hc
              simp [Tm.toList] at hb; subst hb
              exact hEmpty3
            | 1 =>
              simp [natDecl] at hc; subst hc
              simp [Tm.toList] at hb; subst hb
              exact hBranch1
            | c + 2 => simp [natDecl] at hc)
          (fun c C b k ψ e hc _ hbk => by
            match c with
            | 0 | 1 => simp [natDecl] at hc; subst hc; simp at hbk
            | c + 2 => simp [natDecl] at hc)
          hVarY
      have hArr2 : HasTy S 0 .one [.arrow NatTy (.univ 0), NatTy] (.arrow NatTy (.univ 0)) (.univ 1) :=
        .pi (.cumul (by decide) hNat2) (.univ (by decide) hW3)
      have hLamY : HasTy S 0 .one [.arrow NatTy (.univ 0), NatTy]
          (.lam NatTy (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0))) (.arrow NatTy (.univ 0)) :=
        .lam hArr2 hInnerElim
      have hArr1 : HasTy S 0 .one [NatTy] (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) (.univ 1) :=
        .pi hArrNatU0_1 hArr2
      have hLamIh : HasTy S 0 .one [NatTy]
          (.lam (.arrow NatTy (.univ 0)) (.lam NatTy (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0)))) (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) :=
        .lam hArr1 hLamY
      have hArr0 : HasTy S 0 .one []
          (.arrow NatTy (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0)))) (.univ 1) :=
        .pi (.cumul (by decide) hNatTy) hArr1
      exact .lam hArr0 hLamIh
    exact .app hStepLam hZero
  have hBetaS1 : EqTm S 0 .one [] (.app leStepBranch nzero)
      (.lam (.arrow NatTy (.univ 0))
        (.lam NatTy
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0))))
      (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) :=
    .piBeta hStepBody1Ty
  have hElim0Ty : HasTy S 0 .one [] elim0 (.arrow NatTy (.univ 0)) :=
    .eqR (.piBeta (.app hLeBodyTy hZero))
  have hBetaS1App : EqTm S 0 .one [] (.app (.app leStepBranch nzero) elim0)
      (.app (.lam (.arrow NatTy (.univ 0))
        (.lam NatTy
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0)))) elim0)
      (.arrow NatTy (.univ 0)) :=
    .app hBetaS1 (.refl hElim0Ty)
  have hBetaS2 : EqTm S 0 .one []
      (.app (.lam (.arrow NatTy (.univ 0))
        (.lam NatTy
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0)))) elim0)
      (.lam NatTy
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (elim0.shift.shift.shift) (.var 1)))) .tnil))
          (.var 0)))
      (.arrow NatTy (.univ 0)) :=
    .piBeta (.eqR hBetaS1App)
  have hBetaS2App : EqTm S 0 .one [] (.app (.app (.app leStepBranch nzero) elim0) nzero)
      (.app (.lam NatTy
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (elim0.shift.shift.shift) (.var 1)))) .tnil))
          (.var 0))) nzero)
      (.univ 0) :=
    .app (.trans hBetaS1App hBetaS2) (.refl hZero)
  have hBetaS3 : EqTm S 0 .one []
      (.app (.lam NatTy
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (elim0.shift.shift.shift) (.var 1)))) .tnil))
          (.var 0))) nzero)
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (elim0.shift.shift) (.var 1)))) .tnil))
        nzero)
      (.univ 0) :=
    .piBeta (.eqR hBetaS2App)
  have hInnerElimRed : EqTm S 0 .one []
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (elim0.shift.shift) (.var 1)))) .tnil))
        nzero)
      EmptyTy (.univ 0) :=
    .elimCon hNatDecl (c := 0) rfl rfl rfl rfl rfl (.nil wf_nil) (.eqR hBetaS3)
  exact .trans hLe10Eq1 (.trans hLe10Eq2 (.trans hLe10Eq3 (.trans hBetaS2App (.trans hBetaS3 hInnerElimRed))))

/-- Any closed proof of `1 ≤ 0` in a well-formed F2 signature extending `f2Prelude`
    produces a closed term of `(A : U₀) → A`. -/
theorem le10_to_all {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {t : Tm} (ht : HasTy S 0 .one [] t le10) :
    HasTy S 0 .one []
      (.lam (.univ 0) (.elim emptyIdx .tnil (.var 1) .tnil t.shift))
      (.pi (.univ 0) (.var 0)) := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) :=
    lookup_of_prefix hExt (by decide)
  have htEmpty : HasTy S 0 .one [] t EmptyTy :=
    .conv ht (le10_eq_empty hExt)
  exact Base.all_of_empty hEmptyDecl htEmpty

end LyrenSoundness.F2
