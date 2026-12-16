import LayerTB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTB
open FaceZ





variable {η γ ρ : K} {R i₀ D Y Q : ResidueField O} {i : ℂ}

noncomputable def turn (i : ℂ) := algebraMap ℂ K i
noncomputable def tilt (h : Ready u m) (i : ℂ) :=
  W h + turn i * realInclusion m.a * ((k h)⁻¹)^2
noncomputable def shift (h : Ready u m) (i : ℂ) :=
  torque h-turn i*(tilt h i-X h)-realInclusion m.lam/2
noncomputable def sh1 (h : Ready u m) (i : ℂ) :=
  δ (torque h)-turn i*(-(tilt h i)^2-δ (X h))
noncomputable def sh2 (h : Ready u m) (i : ℂ) :=
  δ (δ (torque h))-turn i*(2*(tilt h i)^3-δ (δ (X h)))
noncomputable def sh3 (h : Ready u m) (i : ℂ) :=
  δ (δ (δ (torque h)))-turn i*(-6*(tilt h i)^4-δ (δ (δ (X h))))

theorem root {F : Type} [Field F] (f : ℂ →+* F) (hi : i^2= -1) :
    (f i)^2= -1 := by rw [←map_pow,hi,map_neg,map_one]

theorem shiftMem (h : Ready u m) (i : ℂ) :
    tilt h i ∈ intrinsic h ∧ shift h i ∈ intrinsic h ∧
    sh1 h i ∈ intrinsic h ∧ sh2 h i ∈ intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have t : turn i∈intrinsic h := (intrinsic h).algebraMap_mem _
  have a : realInclusion m.a∈intrinsic h := (intrinsic h).algebraMap_mem _
  have c : realInclusion m.lam∈intrinsic h := (intrinsic h).algebraMap_mem _
  have u : tilt h i∈intrinsic h := add_mem (l (first_coords h).2.1)
    (mul_mem (mul_mem t a) (pow_mem (inv_mem ((intrinsic_jets h 0).1)) 2))
  have x := l (first_coords h).2.2.2
  have y : torque h ∈ intrinsic h := torsion_mem h
  have d := intrinsic_stable h _ x
  have f := intrinsic_stable h _ y
  have two : (2:K) ∈ intrinsic h := (intrinsic h).natCast_mem 2
  exact ⟨u,sub_mem (sub_mem y (mul_mem t (sub_mem u x))) (div_mem c two),
    sub_mem f (mul_mem t (sub_mem (neg_mem (pow_mem u 2)) d)),
    sub_mem (intrinsic_stable h _ f) (mul_mem t
      (sub_mem (mul_mem two (pow_mem u 3)) (intrinsic_stable h _ d)))⟩

theorem law (h : Ready u m) (hi : i^2= -1) :
    δ (tilt h i)+(tilt h i)^2 =
      -q68 h-2*realInclusion m.a*shift h i*(k h)⁻¹^2 := by
  have ii : (turn i)^2= -1 := root (algebraMap ℂ K) hi
  have z : δ (turn i)=0 := δ.map_algebraMap _
  have a : δ (realInclusion m.a)=0 := δ.map_algebraMap _
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have dinv : δ (((k h)⁻¹)^2) = -2*X h*((k h)⁻¹)^2 := by
    rw [pow_two,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul,dk]
    field_simp
    <;> ring
  have dw : δ (W h)+q68 h+W h^2 =
      realInclusion m.a*realInclusion m.lam*(k h)⁻¹^2 -
      (realInclusion m.a)^2*(k h)⁻¹^4 - 2*realInclusion m.a*torque h*(k h)⁻¹^2 := by
    have u := shear_law h
    change δ (W h)+q68 h+W h^2 = realInclusion m.a*realInclusion m.lam/k h^2 -
      (realInclusion m.a)^2/k h^4 - 2*(realInclusion m.a*torque h/k h^2) at u
    simp only [div_eq_mul_inv,←inv_pow] at u
    linear_combination u
  unfold shift tilt
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dinv,Derivation.leibniz δ (turn i),
    smul_eq_mul,smul_eq_mul,z,a]
  linear_combination dw-((realInclusion m.a)^2*(k h)⁻¹^4)*ii

theorem offset1 (h : Ready u m) (i : ℂ) :
    sh1 h i-δ (shift h i) = turn i*(δ (tilt h i)+(tilt h i)^2) := by
  have z : δ (turn i)=0 := δ.map_algebraMap _
  have c : δ (realInclusion m.lam/2)=0 := by
    simpa only [map_div₀,map_ofNat,realInclusion] using δ.map_algebraMap ((m.lam:ℂ)/2)
  unfold shift sh1
  rw [map_sub,c,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub]
  ring

theorem offset2 (h : Ready u m) (i : ℂ) :
    sh2 h i-δ (sh1 h i) = -2*turn i*tilt h i*(δ (tilt h i)+(tilt h i)^2) := by
  have z : δ (turn i)=0 := δ.map_algebraMap _
  unfold sh2 sh1
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub,map_neg,
    pow_two,Derivation.leibniz,smul_eq_mul]
  ring

theorem offset3 (h : Ready u m) (i : ℂ) :
    sh3 h i-δ (sh2 h i) = 6*turn i*(tilt h i)^2*(δ (tilt h i)+(tilt h i)^2) := by
  have z : δ (turn i)=0 := δ.map_algebraMap _
  have c : δ 2=0 := nat_d67 δ 2
  unfold sh3 sh2
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,c,pow_succ (tilt h i) 2,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow_two,Derivation.leibniz,smul_eq_mul]
  ring

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
