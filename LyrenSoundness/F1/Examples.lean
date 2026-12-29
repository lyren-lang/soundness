import LyrenSoundness.F1.Checker

/-!
# Executable examples for the verified F1 type checker

Demonstrates that `checkUnit` accepts real F1 units covering:
- Arithmetic normal forms (`2*(m+n) = n+m+(m+n)`, `(m+n)^2 = m^2 + 2*m*n + n^2`)
- Order proofs (`leRefl`, `leBound`, `leAdd`, `leMul`, `leScale`, `leRefute`, `leIrr`),
  including `cell` and `squares` from chapter 12
- `natElim` with Lyren's `recur` rule (`double (n + 2) = double n + 4` by `idRefl`)
- Identity types (`Id`, `idRefl`, `idElim` computing strictly on `idRefl`)
- Cubical paths (`PathP`, `IPi`, `transp`, `hcomp`)
- `bool` + `boolElim`, `u32`, transparent and `opaque` definitions
- Parameterized recursive inductive types (`Empty`, `List` with `len` computing on `cons`)

And rejects invalid units (`1 ≤ 0`, `5 ≤ 3`, `m * n = m * m`, unfolding `opaque` definitions,
ill-typed terms).
-/

namespace LyrenSoundness.F1.Examples

open KubusCore (I)

private def arrow (A B : Tm) : Tm := .pi A B.shift

/-! ## Example 1: Arithmetic normal forms and orders (chapter 12) -/

/-- `∀ m n : nat, Id nat (2 * (m + n)) (n + m + (m + n))` -/
def arithDistTy : Tm :=
  .pi .nat (.pi .nat (.idTy .nat
    (.natMul (.natLit 2) (.natAdd (.var 1) (.var 0)))
    (.natAdd (.natAdd (.var 0) (.var 1)) (.natAdd (.var 1) (.var 0)))))

def arithDistBody : Tm :=
  .lam .nat (.lam .nat (.idRefl .nat (.natMul (.natLit 2) (.natAdd (.var 1) (.var 0)))))

/-- `∀ m n : nat, Id nat ((m + n) * (m + n)) (m*m + 2*m*n + n*n)` -/
def arithSqTy : Tm :=
  .pi .nat (.pi .nat (.idTy .nat
    (.natMul (.natAdd (.var 1) (.var 0)) (.natAdd (.var 1) (.var 0)))
    (.natAdd (.natAdd (.natMul (.var 1) (.var 1))
      (.natMul (.natLit 2) (.natMul (.var 1) (.var 0))))
      (.natMul (.var 0) (.var 0)))))

def arithSqBody : Tm :=
  .lam .nat (.lam .nat (.idRefl .nat
    (.natMul (.natAdd (.var 1) (.var 0)) (.natAdd (.var 1) (.var 0)))))

/-- `cell` of chapter 12:
    `∀ i j w h : nat, i + 1 ≤ h → j + 1 ≤ w → i * w + j + 1 ≤ h * w`. -/
def cellTy : Tm :=
  -- under 4 nat binders: 0 = h, 1 = w, 2 = j, 3 = i (note `arrow` shifts its codomain)
  .pi .nat (.pi .nat (.pi .nat (.pi .nat
    (arrow (.le (.natAdd (.var 3) (.natLit 1)) (.var 0))
      (arrow (.le (.natAdd (.var 2) (.natLit 1)) (.var 1))
        (.le (.natAdd (.natAdd (.natMul (.var 3) (.var 1)) (.var 2)) (.natLit 1))
             (.natMul (.var 0) (.var 1))))))))

def cellBody : Tm :=
  -- vars under 6 binders: 0 = q (j+1 ≤ w), 1 = p (i+1 ≤ h), 2 = h, 3 = w, 4 = j, 5 = i
  .lam .nat (.lam .nat (.lam .nat (.lam .nat
    (.lam (.le (.natAdd (.var 3) (.natLit 1)) (.var 0))
      (.lam (.le (.natAdd (.var 3) (.natLit 1)) (.var 2))
        (.leBound
          (.natAdd (.natAdd (.natMul (.var 5) (.var 3)) (.var 4)) (.natLit 1))
          (.natMul (.var 2) (.var 3))
          (.leAdd (.leScale (.var 3) (.var 1)) (.var 0))))))))

/-- `squares` of chapter 12:
    `∀ m n : nat, m ≤ n → 2 * m * n ≤ m * m + n * n`. -/
def squaresTy : Tm :=
  -- under 2 nat binders: 0 = n, 1 = m (`arrow` shifts codomain)
  .pi .nat (.pi .nat
    (arrow (.le (.var 1) (.var 0))
      (.le (.natMul (.natLit 2) (.natMul (.var 1) (.var 0)))
           (.natAdd (.natMul (.var 1) (.var 1)) (.natMul (.var 0) (.var 0))))))

def squaresBody : Tm :=
  -- vars: 0 = s (m ≤ n), 1 = n, 2 = m
  .lam .nat (.lam .nat (.lam (.le (.var 1) (.var 0))
    (.leBound
      (.natMul (.natLit 2) (.natMul (.var 2) (.var 1)))
      (.natAdd (.natMul (.var 2) (.var 2)) (.natMul (.var 1) (.var 1)))
      (.leMul (.var 0) (.var 0)))))

/-- Refutation: `∀ n : nat, n + 1 ≤ n → Id bool true false`. -/
def refuteTy : Tm :=
  .pi .nat (arrow (.le (.natAdd (.var 0) (.natLit 1)) (.var 0))
    (.idTy .bool .btrue .bfalse))

def refuteBody : Tm :=
  .lam .nat (.lam (.le (.natAdd (.var 0) (.natLit 1)) (.var 0))
    (.leRefute (.var 0) (.idTy .bool .btrue .bfalse)))

/-- Order proof irrelevance: `∀ m n : nat, ∀ p q : m ≤ n, Id (m ≤ n) p q`. -/
def leIrrTy : Tm :=
  .pi .nat (.pi .nat
    (.pi (.le (.var 1) (.var 0))
      (.pi (.le (.var 2) (.var 1))
        (.idTy (.le (.var 3) (.var 2)) (.var 1) (.var 0)))))

def leIrrBody : Tm :=
  .lam .nat (.lam .nat
    (.lam (.le (.var 1) (.var 0))
      (.lam (.le (.var 2) (.var 1))
        (.idRefl (.le (.var 3) (.var 2)) (.var 1)))))

/-! ## Example 2: `natElim` and Lyren's `recur` rule -/

/-- `double : nat → nat` defined by `natElim`. -/
def doubleDef : Decl :=
  .defDecl (arrow .nat .nat) 0
    (.lam .nat
      (.natElim (.lam .nat .nat) (.natLit 0)
        (.lam .nat (.lam .nat (.natAdd (.var 0) (.natLit 2))))
        (.var 0)))
    false

/-- `∀ n : nat, Id nat (double (n + 2)) (double n + 4)` proved strictly by `idRefl`! -/
def doubleRecurDef (doubleIdx : Nat) : Decl :=
  .defDecl
    (.pi .nat (.idTy .nat
      (.app (.const doubleIdx) (.natAdd (.var 0) (.natLit 2)))
      (.natAdd (.app (.const doubleIdx) (.var 0)) (.natLit 4))))
    0
    (.lam .nat (.idRefl .nat (.app (.const doubleIdx) (.natAdd (.var 0) (.natLit 2)))))
    false

/-! ## Example 3: Identity type `Id` with strict `idElim` computation -/

/-- `symm : ∀ (A : U₀) (x y : A), Id A x y → Id A y x`. -/
def symmDef : Decl :=
  .defDecl
    -- under A (2), x (1), y (0): Id A x y → Id A y x (`arrow` shifts codomain)
    (.pi (.univ 0) (.pi (.var 0) (.pi (.var 1)
      (arrow (.idTy (.var 2) (.var 1) (.var 0))
        (.idTy (.var 2) (.var 0) (.var 1))))))
    1
    (.lam (.univ 0) (.lam (.var 0) (.lam (.var 1)
      (.lam (.idTy (.var 2) (.var 1) (.var 0))
        -- vars: 0 = p : Id A x y, 1 = y, 2 = x, 3 = A
        (.idElim (.var 3) (.var 2)
          (.lam (.var 3) (.lam (.idTy (.var 4) (.var 3) (.var 0)) (.idTy (.var 5) (.var 1) (.var 4))))
          (.idRefl (.var 3) (.var 2))
          (.var 1) (.var 0))))))
    false

/-- `∀ (A : U₀) (x : A), Id (Id A x x) (symm A x x (idRefl A x)) (idRefl A x)` by `idRefl`. -/
def symmBetaDef (symmIdx : Nat) : Decl :=
  .defDecl
    (.pi (.univ 0) (.pi (.var 0)
      (.idTy (.idTy (.var 1) (.var 0) (.var 0))
        (.app (.app (.app (.app (.const symmIdx) (.var 1)) (.var 0)) (.var 0))
          (.idRefl (.var 1) (.var 0)))
        (.idRefl (.var 1) (.var 0)))))
    1
    (.lam (.univ 0) (.lam (.var 0)
      (.idRefl (.idTy (.var 1) (.var 0) (.var 0)) (.idRefl (.var 1) (.var 0)))))
    false

/-! ## Example 4: Cubical paths, `transp`, `hcomp`, `bool`, `u32`, `opaque` -/

/-- Constant path `∀ (A : U₀) (x : A), PathP (_. A) x x`. -/
def constPathDef : Decl :=
  .defDecl
    (.pi (.univ 0) (.pi (.var 0) (.path (.var 1) (.var 0) (.var 0))))
    1
    (.lam (.univ 0) (.lam (.var 0) (.plam (.var 0))))
    false

/-- `transp` and `hcomp` compute strictly on `nat`. -/
def kanNatDef : Decl :=
  .defDecl
    (.idTy .nat
      (.transp .nat .zero (.hcomp .nat .zero .abort (.natLit 42)))
      (.natLit 42))
    0
    (.idRefl .nat (.natLit 42))
    false

/-- `notBool : bool → bool` and `Id bool (notBool true) false`. -/
def notBoolDef : Decl :=
  .defDecl (arrow .bool .bool) 0
    (.lam .bool (.boolElim (.lam .bool .bool) .bfalse .btrue (.var 0)))
    false

def notBoolTestDef (notIdx : Nat) : Decl :=
  .defDecl (.idTy .bool (.app (.const notIdx) .btrue) .bfalse) 0
    (.idRefl .bool .bfalse)
    false

/-- A `u32` constant and an `opaque` natural number definition. -/
def u32Def : Decl :=
  .defDecl .u32 0 (.u32Lit 42) false

def opaqueSecretDef : Decl :=
  .defDecl .nat 0 (.natLit 10) true

/-! ## Example 5: Parameterized inductive types (`Empty` and `List`) -/

/-- `List (A : U₀)` with `nil` (ctor 0) and `cons (x : A) (xs : List A)` (ctor 1). -/
def listDataDecl : DataDecl :=
  { level := 1
    params := [.univ 0]
    ctors := [
      { nonRec := [], numRec := 0 },          -- nil
      { nonRec := [.var 0], numRec := 1 }     -- cons (head : A) (tail : List A)
    ] }

/-- `exFalso : ∀ (A : U₀), Empty → A` using `dataElim` with 0 methods. -/
def exFalsoDef (emptyIdx : Nat) : Decl :=
  .defDecl (.pi (.univ 0) (arrow (.data emptyIdx .tnil) (.var 0))) 1
    (.lam (.univ 0) (.lam (.data emptyIdx .tnil)
      (.dataElim emptyIdx .tnil (.lam (.data emptyIdx .tnil) (.var 2)) .tnil (.var 0))))
    false

/-- `len : ∀ (A : U₀), List A → nat` using `dataElim`. -/
def listLenDef (listIdx : Nat) : Decl :=
  .defDecl (.pi (.univ 0) (arrow (.data listIdx (.tcons (.var 0) .tnil)) .nat)) 1
    (.lam (.univ 0) (.lam (.data listIdx (.tcons (.var 0) .tnil))
      (.dataElim listIdx (.tcons (.var 1) .tnil)
        (.lam (.data listIdx (.tcons (.var 1) .tnil)) .nat)
        (.tcons (.natLit 0)
          (.tcons (.lam (.var 1) (.lam (.data listIdx (.tcons (.var 2) .tnil))
            (.lam .nat (.natAdd (.var 0) (.natLit 1)))))
            .tnil))
        (.var 0))))
    false

/-- `Id nat (len nat (cons 10 (cons 20 nil))) 2` proved strictly by `idRefl`. -/
def listLenTestDef (listIdx lenIdx : Nat) : Decl :=
  let ps := TmList.tcons .nat .tnil
  let nilNat := Tm.ctor listIdx 0 ps .tnil
  let list2 := Tm.ctor listIdx 1 ps (.tcons (.natLit 10)
    (.tcons (.ctor listIdx 1 ps (.tcons (.natLit 20) (.tcons nilNat .tnil))) .tnil))
  .defDecl (.idTy .nat (.app (.app (.const lenIdx) .nat) list2) (.natLit 2)) 0
    (.idRefl .nat (.natLit 2))
    false

/-! ## Combined showcase unit accepted by `checkUnit` -/

def mainUnit : Sig :=
  [ .defDecl arithDistTy 0 arithDistBody false,    -- 0
    .defDecl arithSqTy 0 arithSqBody false,        -- 1
    .defDecl cellTy 0 cellBody false,              -- 2
    .defDecl squaresTy 0 squaresBody false,        -- 3
    .defDecl refuteTy 0 refuteBody false,          -- 4
    .defDecl leIrrTy 0 leIrrBody false,            -- 5
    doubleDef,                                     -- 6
    doubleRecurDef 6,                              -- 7
    symmDef,                                       -- 8
    symmBetaDef 8,                                 -- 9
    constPathDef,                                  -- 10
    kanNatDef,                                     -- 11
    notBoolDef,                                    -- 12
    notBoolTestDef 12,                             -- 13
    u32Def,                                        -- 14
    opaqueSecretDef,                               -- 15
    .dataDecl emptyDataDecl,                       -- 16
    exFalsoDef 16,                                 -- 17
    .dataDecl listDataDecl,                        -- 18
    listLenDef 18,                                 -- 19
    listLenTestDef 18 19                           -- 20
  ]

theorem mainUnit_accepted : (checkUnit 40 mainUnit).isOk = true := by decide

/-- By `checker_consistent_ok`, no closed term in `mainUnit` proves `1 ≤ 0`. -/
theorem mainUnit_consistent (t : Tm) :
    ¬ HasTy mainUnit 0 .one [] t (.le (.natLit 1) (.natLit 0)) :=
  checker_consistent_ok mainUnit_accepted t

/-! ## Invalid units rejected by `checkUnit` -/

/-- `1 ≤ 0` via `leRefl` is rejected. -/
def badOneLeZero : Sig :=
  [.defDecl (.le (.natLit 1) (.natLit 0)) 0 (.leRefl (.natLit 1) (.natLit 0)) false]

theorem badOneLeZero_rejected : (checkUnit 20 badOneLeZero).isOk = false := by decide

/-- `5 ≤ 3` via `leRefl` is rejected. -/
def badFiveLeThree : Sig :=
  [.defDecl (.le (.natLit 5) (.natLit 3)) 0 (.leRefl (.natLit 5) (.natLit 3)) false]

theorem badFiveLeThree_rejected : (checkUnit 20 badFiveLeThree).isOk = false := by decide

/-- `∀ m n, Id nat (m * n) (m * m)` by `idRefl` is rejected. -/
def badMulEq : Sig :=
  [.defDecl (.pi .nat (.pi .nat (.idTy .nat (.natMul (.var 1) (.var 0)) (.natMul (.var 1) (.var 1))))) 0
    (.lam .nat (.lam .nat (.idRefl .nat (.natMul (.var 1) (.var 0))))) false]

theorem badMulEq_rejected : (checkUnit 20 badMulEq).isOk = false := by decide

/-- Unfolding an `opaque` definition is rejected. -/
def badOpaqueUnfold : Sig :=
  [ opaqueSecretDef,
    .defDecl (.idTy .nat (.const 0) (.natLit 10)) 0 (.idRefl .nat (.natLit 10)) false ]

theorem badOpaqueUnfold_rejected : (checkUnit 20 badOpaqueUnfold).isOk = false := by decide

/-- Applying a natural number as a function is rejected. -/
def badApp : Sig :=
  [.defDecl .nat 0 (.app (.natLit 0) (.natLit 1)) false]

theorem badApp_rejected : (checkUnit 20 badApp).isOk = false := by decide

end LyrenSoundness.F1.Examples
