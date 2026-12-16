import Basis51

/-! Normalize curvature by its own nonzero residual value. The coefficient
field remains in the valuation ring, so its image embeds in the residue
field. The first three normalized shear derivatives vanish by the
velocity-pole bounds, before either fourth derivative is assumed integral. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem supply_speed (h : Ready u m) (branch : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e w ξ : O} {R I A B' : ResidueField O} (jet : CurvJet h e 2 R)
    (i : Reduces O ((w:K)*(normJet h e 3 (k h)/k h)) I)
    (a : Reduces O ((ξ:K)*(w:K)*(normJet h e 4 (k h)/k h)) A)
    (b : Reduces O ((ξ:K)*(w:K)*normJet h e 4 (j h)) B') :
    ∃ C J, VelocitySeed h (⟨(X h)⁻¹,e,w,small⟩ : Fast.Scale O) ξ C J R I A B' := by
  have consts : ConstantsIn O := fun z => base _ ((Coefficients h).algebraMap_mem z)
  obtain ⟨kc,wc,_,dj,_⟩ := coeff_coords h
  have jc := (shear_first h kc wc).1
  let C := residue O (⟨k h,base _ kc⟩ : O)
  let J := residue O (⟨j h,base _ jc⟩ : O)
  have hk : Reduces O (k h) C := Reduces.self (⟨_,base _ kc⟩ : O)
  have hj : Reduces O (j h) J := Reduces.self (⟨_,base _ jc⟩ : O)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have cn : C ≠ 0 := by
    intro eq
    have inv : Reduces O (k h)⁻¹ _ := Reduces.self (⟨_,base _ (inv_mem kc)⟩ : O)
    have prod := hk.mul inv
    rw [mul_inv_cancel₀ nk,eq,zero_mul] at prod
    exact zero_ne_one (prod.unique (Reduces.one _))
  let ε := (X h)⁻¹
  have nz : X h ≠ 0 := by rintro h0;exact out (h0.symm ▸ O.zero_mem)
  have dk : Reduces O (ε * δ (k h)) C := by
    have eq : δ (k h) = X h * k h := (div_mul_cancel₀ _ nk).symm
    rw [eq,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    exact hk
  have j1 : Reduces O (ε * δ (j h)) 0 := by
    have fixed : Reduces O (δ (j h)) _ := Reduces.self (⟨_,base _ dj⟩ : O)
    simpa only [zero_mul] using small.mul fixed
  have one := curv_one h base out e
  have two := curv_mem h base jet
  have j2 : Reduces O (ε^2*(e:K)*δ (δ (j h))) 0 := by
    have z := shear_zero h branch base small e 1 (by
      intro n hi hn
      interval_cases n
      exact one)
    change Reduces O (ε^2*(e:K)^1*δ (δ (j h))) 0 at z
    rwa [pow_one] at z
  have j3 : Reduces O (ε^3*(e:K)^2*(w:K)*δ (δ (δ (j h)))) 0 := by
    have z := shear_zero h branch base small e 2 (by
      intro n hi hn
      interval_cases n
      · exact one
      · exact two)
    change Reduces O (ε^3*(e:K)^2*δ (δ (δ (j h)))) 0 at z
    convert z.mul (Reduces.self w) using 1 <;> ring
  have k2 : Reduces O (ε^2*(e:K)*δ (δ (k h))) (C*R) := by
    have z := hk.mul jet
    rw [mul_div_cancel₀ _ nk] at z
    change Reduces O (ε^2*(e:K)^1*δ (δ (k h))) _ at z
    rwa [pow_one] at z
  have k3 : Reduces O (ε^3*(e:K)^2*(w:K)*δ (δ (δ (k h)))) (C*I) := by
    have z := hk.mul i
    rw [mul_left_comm (k h),mul_div_cancel₀ _ nk] at z
    change Reduces O ((w:K)*(ε^3*(e:K)^2*δ (δ (δ (k h))))) _ at z
    convert z using 1
    ring
  have k4 : Reduces O (ε^4*(e:K)^3*(w:K)*(ξ:K)*δ (δ (δ (δ (k h))))) (C*A) := by
    have z := hk.mul a
    rw [mul_left_comm (k h),mul_div_cancel₀ _ nk] at z
    change Reduces O ((ξ:K)*(w:K)*(ε^4*(e:K)^3*δ (δ (δ (δ (k h)))))) _ at z
    convert z using 1
    ring
  have j4 : Reduces O (ε^4*(e:K)^3*(w:K)*(ξ:K)*δ (δ (δ (δ (j h))))) B' := by
    change Reduces O ((ξ:K)*(w:K)*(ε^4*(e:K)^3*δ (δ (δ (δ (j h)))))) _ at b
    convert b using 1
    ring
  obtain ⟨u0,w0,u1,w1,u2,w2⟩ := Fast.coordinates h
  have ew := ((Reduces.self ξ).mul (Reduces.self w)).mul (Reduces.self e)
  refine ⟨C,J,consts,cn,⟨_,u0,?_,?_,?_⟩,⟨_,w0,?_,?_,?_⟩,⟨_,u1,?_,?_,?_⟩,
    ⟨_,w1,?_,?_,?_⟩,⟨_,u2,?_,?_,?_⟩,⟨_,w2,?_,?_,?_⟩⟩
  all_goals simp only [pow_zero,one_mul,mul_one,pow_one,
    show 0+1=1 from rfl,show 1+1=2 from rfl,show 2+1=3 from rfl,
    show 0+2=2 from rfl,show 1+2=3 from rfl,show 2+2=4 from rfl]
  · exact hk
  · convert dk.mul (Reduces.self e) using 1; unfold ε; ring
  · convert ew.mul k2 using 1 <;> ring
  · exact hj
  · convert j1.mul (Reduces.self e) using 1 <;> ring
  · convert ew.mul j2 using 1 <;> ring
  · exact dk
  · exact k2
  · convert (Reduces.self ξ).mul k3 using 1 <;> ring
  · exact j1
  · exact j2
  · convert (Reduces.self ξ).mul j3 using 1 <;> ring
  · exact k2
  · exact k3
  · exact k4
  · exact j2
  · exact j3
  · exact j4

end QSR.Integration.Ord.AxisField.Lower
