import Poly68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def Expr68.code (g : ℕ → Pack.Data) : Expr68 → Pack.Data :=
  @Expr68.rec (fun _ => Pack.Data) g Data.lit (fun _ a => a.neg) (fun _ _ a b => a.mul b)
    (fun _ _ a b => a.plus b) (fun _ n a => a.power n)

variable {F : Type} [Field F]
theorem Expr68.code_spec {σ τ : ℕ → F} {g : ℕ → Pack.Data}
    (good : ∀ i, Correct σ (τ i) (g i)) (f : Expr68) :
    Correct σ (f.read τ) (f.code g) := by
  induction f with
  | atom i => exact good i
  | lit n => exact Correct.lit σ _
  | neg _ a => exact a.neg
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.power n

noncomputable def ref68 (i : ℕ) := Data.atom (4+i)

noncomputable def equal68 (p : ℕ → Expr68) (f q : Expr68) : Bool :=
  zeroCheck ((f.code (fun i => (p i).code ref68)).plus (q.code ref68).neg)

theorem expr_equal68 [CharZero F] (v : ℕ → F) (p : ℕ → Expr68) (f q : Expr68)
    (eq : equal68 p f q = true) :
    f.read (fun i => (p i).read v) = q.read v := by
  let σ : ℕ → F := fun i => if i < 4 then 1 else v (i-4)
  have nz : Pack.basis σ ≠ 0 := by change (1:F)*1 ≠ 0; simp
  have val (i : ℕ) : Correct σ (v i) (ref68 i) := by
    have e : σ (4+i) = v i := by simp [σ]
    rw [← e]
    exact Correct.atom σ (4+i)
  have ok (i : ℕ) := (p i).code_spec val
  exact add_neg_eq_zero.mp (zero_spec ((f.code_spec ok).plus (q.code_spec val).neg) nz eq)

noncomputable def at68 (c w u x y dx dy ddx ddy : F) (i : ℕ) : F :=
  Nat.casesOn (motive := fun _ => F) i (c) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (w) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (u) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (x) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (y) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (dx) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (dy) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (ddx) (fun _ =>
    ddy))))))))

noncomputable def expanded68 (c w u x y dx dy ddx ddy : F) (i : ℕ) : F :=
  Nat.casesOn (motive := fun _ => F) i (c) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (w) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (x) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (x^2+dx) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (x^3+3*x*dx+ddx) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (w1_68 c w u x y dx dy ddx ddy) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (w2_68 c w u x y dx dy ddx ddy) (fun i =>
    Nat.casesOn (motive := fun _ => F) i (w3_68 c w u x y dx dy ddx ddy) (fun _ =>
    w4_68 c w u x y dx dy ddx ddy))))))))

end QSR.Integration.Ord.AxisField.Lower
