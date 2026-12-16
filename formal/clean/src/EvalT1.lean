import RunT1
import ReadW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}

theorem zero_spec [CharZero F] {x : F} {p : Data} (a : Correct σ x p) (nz : basis σ ≠ 0)
    (c : zeroCheck p = true) : x = 0 := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨s,_,e⟩ := a u
  have hp : p.p = .nil := by
    cases h : p.p with
    | nil => rfl
    | node => rw [h] at v; exact False.elim (Bool.false_ne_true v)
  rw [hp] at e
  have sn : (p.s:F) ≠ 0 := Nat.cast_ne_zero.mpr s
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (show x*(p.s:F)*basis σ^p.d=0 from e.symm)).resolve_right
    (pow_ne_zero _ nz))).resolve_right sn

open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem basis_ne : basis (symbolW0q h r) ≠ 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact mul_ne_zero nk na

theorem runCode_spec (x : Term55) : Correct (symbolW0q h r) (readW0q h r x) (runCode x) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse (basis_ne h r)
  | der _ a => intro f; contradiction
  | sub x y a b =>
    change Correct _ (readW0q h r x - readW0q h r y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (readW0q h r x / readW0q h r y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse (basis_ne h r))
  | pow x n a => exact a.power n

theorem check_equal (x y : Term55) (e : zeroCheck (runCode (.sub x y)) = true) :
    readW0q h r x = readW0q h r y := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact sub_eq_zero.mp (zero_spec (runCode_spec h r (.sub x y)) (basis_ne h r) e)

end QSR.Integration.Ord.AxisField.Lower.PackT
