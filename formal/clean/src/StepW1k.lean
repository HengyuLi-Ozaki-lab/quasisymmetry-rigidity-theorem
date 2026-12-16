import LowW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {x y z D : ResidueField O} {γ v : K}

theorem productW1k (mg : γ∈intrinsic h) (ng : γ≠0) (mv : v∈intrinsic h)
    (dg : Reduces O (η*δ γ/γ) x) (val : Reduces O (γ*v) y)
    (dz : Reduces O (γ*η*δ v) z) : Pair74 h O η 1 y (x*y+z) := by
  refine ⟨_,mul_mem mg mv,by rw [one_mul];exact val,?_⟩
  rw [one_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  convert (dg.mul val).add dz using 1
  field_simp
  ring

theorem recoverW1k (lg : LogW1e h O η) (mg : γ∈intrinsic h) (ng : γ≠0) (mv : v∈intrinsic h)
    (dg : Reduces O (η*δ γ/γ) x) (val : Reduces O (γ*v) y)
    (dy : Pair74 h O η 1 y D) : Reduces O (γ*η*δ v) (D-x*y) := by
  have r : γ*η*δ v∈O := by simpa only [pow_one] using multW1i h lg mv (as_member val) 1
  have dv := Reduces.self (⟨_,r⟩:O)
  have e := dy.uniqueLogW1e lg (productW1k mg ng mv dg val dv)
  rw [e,add_sub_cancel_left]
  exact dv

theorem stepW1k (ne : η≠0) (ng : γ≠0) (dg : Reduces O (η*δ γ/γ) x)
    (de : Reduces O (δ η) y) : Reduces O (η*δ (γ*η)/(γ*η)) (x+y) := by
  convert dg.add de using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem logW1k (co : ConstantsIn O) (lg : LogW1e h O η) (me : η∈intrinsic h)
    (ne : η≠0) (ox : Reduces O (η*X h) x)
    (val : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (dv : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) (-2*y)) :
    Reduces O (η*δ ((k h)⁻¹^2*η)/((k h)⁻¹^2*η)) (-y) ∧ Reduces O (δ η) (2*x-y) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let g := (k h)⁻¹^2*η
  have mg : g∈intrinsic h := mul_mem (pow_mem (inv_mem (intrinsic_jets h 0).1) _) me
  have ng : g≠0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero nk)) ne
  have dz := Reduces.self (⟨_,lg _ mg⟩:O)
  have c := negPair74 (num2g (h:=h) (η:=η) co 2)
  simp only [Nat.cast_ofNat,neg_zero] at c
  have b := (productW1k mg ng vmemW1i dz val dv).uniqueLogW1e lg c
  have a : Reduces O (η*δ g/g) (-y) := by
    convert dz using 1
    linear_combination b/2
  refine ⟨a,?_⟩
  convert (ox.add ox).add a using 1
  · unfold g X
    simp only [sq,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
    symm
    apply (eq_sub_iff_add_eq'.mp)
    apply (div_eq_iff (show (k h)⁻¹ * (k h)⁻¹ * η ≠ 0 by simpa only [g,sq] using ng)).mpr
    simp only [div_eq_mul_inv]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower
