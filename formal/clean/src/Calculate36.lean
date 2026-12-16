import Forms36

/-! Exact separation of the differentiated tangent traces and the
undifferentiated triangular equations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2600000

theorem derivative_CM (k j x y z : K) (hk : k ≠ 0) :
    δ (CM k j x y z) =
      CM k j (δ x) (δ y) (δ z) + dotM k j (δ k) (δ j) x y z := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have three : δ 3 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (3:ℂ)
  unfold CM dotM
  rw [map_sub]
  simp only [Derivation.map_add,Derivation.leibniz,smul_eq_mul,deriv_div δ 1 _ (pow_ne_zero 2 hk)]
  simp only [Derivation.map_one_eq_zero,Derivation.map_add,Derivation.leibniz,
    smul_eq_mul,map_neg,two,three,pow_two]
  field_simp (config := {maxDischargeDepth := 40})
  ring

theorem derivative_CY (k j x y z : K) (hk : k ≠ 0) :
    δ (CY k j x y z) =
      CY k j (δ x) (δ y) (δ z) + dotY k j (δ k) (δ j) x y z := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have three : δ 3 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (3:ℂ)
  unfold CY dotY
  rw [map_sub]
  simp only [Derivation.map_add,Derivation.leibniz,
    smul_eq_mul,map_neg,two,three,deriv_div δ 1 _ (pow_ne_zero 2 hk)]
  simp only [Derivation.map_one_eq_zero,pow_two,Derivation.leibniz,smul_eq_mul]
  field_simp (config := {maxDischargeDepth := 40})
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def shifts (i : Fin 4) := k h*(p h r).u i () - δ ((p h r).t i ())

theorem exact_shifts :
    let t := fun i => (p h r).t i ()
    let l := fun i => (g h r).lng i ()
    let a := (fr h r).a
    let b := (fr h r).b
    shifts h r 0 = sh0 a b (t 0) (t 1) (t 2) (t 3) (l 0) ∧
    shifts h r 1 = sh1 a b (t 0) (t 1) (t 2) (t 3) (l 1) ∧
    shifts h r 2 = sh2 a b (t 0) (t 1) (t 2) (t 3) (l 2) ∧
    shifts h r 3 = sh3 a b (t 0) (t 1) (t 2) (t 3) (l 3) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hk := (coeff h r).hk
  have eu (i : Fin 4) : (p h r).u i () =
      ((g h r).lng i ()+(2*δ ((p h r).t i ())+
        spin (fr h r) 3 (atY (p h r).t) i.val ()))/(2*k h) := rfl
  intro t l a b
  dsimp only [t,l,a,b,shifts,sh0,sh1,sh2,sh3]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [eu,spin,atY,show (3:Fin 4).val=3 from rfl] <;> field_simp <;> ring!

end QSR.Integration.Ord.AxisField.Third
