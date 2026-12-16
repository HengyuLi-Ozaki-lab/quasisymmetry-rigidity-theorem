import MixedW1k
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

theorem driftW1k (nu : U h≠0) (d : Reduces O ((U h)⁻¹*δ ((k h)⁻¹^2*(U h)⁻¹)/
    ((k h)⁻¹^2*(U h)⁻¹)) 0) :
    Reduces O ((U h)⁻¹*δ (inc (torsion h))/inc (torsion h)) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dg := logInvW1jS (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero nk)) (inv_ne_zero nu)) d
  have id : ((k h)⁻¹^2*(U h)⁻¹)⁻¹=algebraMap ℂ K (m.a:ℂ)*inc (torsion h) := by
    rw [mul_inv_rev,inv_inv,inv_pow,inv_inv,U,div_mul_cancel₀ _ (pow_ne_zero 2 nk)]
  have na : algebraMap ℂ K (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  rw [id,neg_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,
      mul_zero,add_zero] at dg
  rwa [mul_left_comm,mul_div_mul_left _ _ na] at dg

theorem tailW1k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (lg : LogW1e h O η) (me : η∈intrinsic h) (ne : η≠0)
    (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    (hw : W h∈O) (dw : Reduces O (η*δ (W h)) (-2))
    (hx : Reduces O (η*X h) x)
    (vz : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (vt : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) (-2*y))
    (vq : Reduces O ((k h)⁻¹^2*η*η^2*δ (δ (V76 h))) (-4*x*y+2*y^2)) :
    x=0 ∧ y=0 ∧ Reduces O (η/(k h)⁻¹^4) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nt := pow_ne_zero 4 (inv_ne_zero nk)
  have rw' : Reduces O (W h) _ := Reduces.self (⟨_,hw⟩:O)
  rcases O.mem_or_inv_mem (η/(k h)⁻¹^4) with a | a
  · have e : Reduces O ((k h)⁻¹^4/(k h)⁻¹^4) 1 := by rw [div_self nt]; exact Reduces.one O
    have b := Reduces.self (⟨_,a⟩:O)
    obtain ⟨x0,y0,b0⟩ := mixedW1k r rows co lg me ne st se rw' dw hx vz vt vq nt e b (.inr one_ne_zero)
    rw [b0] at b
    exact ⟨x0,y0,b⟩
  rw [inv_div] at a
  have e : Reduces O (η/η) 1 := by rw [div_self ne]; exact Reduces.one O
  exact False.elim (one_ne_zero (mixedW1k r rows co lg me ne st se rw' dw hx vz vt vq ne (Reduces.self (⟨_,a⟩:O)) e (.inl one_ne_zero)).2.2)

end QSR.Integration.Ord.AxisField.Lower
