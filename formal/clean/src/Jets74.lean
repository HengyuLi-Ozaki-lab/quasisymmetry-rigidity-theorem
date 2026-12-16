import Coords74
import Parts73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η*X h) x) (hy : Reduces O (η*y68 h) 0)
    (hd : Reduces O (η^2*δ (X h)) (4*x^2)) (he : Reduces O (η^2*δ (y68 h)) 0)
    {l : K} {u₀ f : ResidueField O}
    (ra : Reduces O (η/l) u₀) (rb : Reduces O ((k h)⁻¹/l) f)

include co st g hw hu hx hy hd he in
theorem jets74 :
    let s := -2*v
    let a := putConstant co (m.a:ℂ)
    Reduces O (S74 h) s ∧ Reduces O (η*δ (S74 h)) (-2*x*s) ∧
    Reduces O (η*J74 h) 0 ∧ δ (W h) ∈ O ∧
    Reduces O (η^2 * read55 h r rb74) (48*a^2*s*x^2) ∧
    Reduces O (η^4 * read55 h r partB73) (3840*a^2*s*x^4) := by
  intro s a
  have hd' : Reduces O (η^2*δ (X h)) (4*x^2-6*x*0+8*0^2) := by simpa using hd
  have he' : Reduces O (η^2*δ (y68 h)) (2*x*0-2*0^2) := by simpa using he
  obtain ⟨k1,k2,_,_,hs,w2,w3,_⟩ := jets73 h co st g hw hu hx hy hd' he'
  obtain ⟨_,t⟩ := parts73 h r co st g hw hu hx hy hd' he'
  have q : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
  have dw : δ (W h) ∈ O := by
    have e := O.toSubring.sub_mem (as_member hs) (O.toSubring.add_mem q (O.pow_mem (as_member hw) 2))
    rwa [add_sub_cancel_left] at e
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have ds : Reduces O (η*δ (S74 h)) (-2*x*s) := by
    have d := g.tiny.mul (Reduces.self (⟨_,dw⟩ : O))
    have dq : δ (q68 h) = 0 := by
      simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,zero_add]
    rw [S74,map_add,map_add,dq,zero_add,pow_two,Derivation.leibniz,smul_eq_mul]
    dsimp only at d
    unfold s
    convert ((hw.mul d).add (hw.mul d)).add w2 using 1 <;> ring
  refine ⟨hs,ds,?_,dw,?_,?_⟩
  · rw [J74]
    unfold s at ds
    change Reduces O (S74 h) (-2*v) at hs
    convert ds.add ((r2.mul hx).mul hs) using 1 <;> ring
  · let a₀ := realInclusion m.a
    have av : Reduces O a₀ a := co.specialize (m.a:ℂ)
    have one : δ (W h) = a₀*δ^[1] (j h) := (scaled_rates68 h 1).symm
    have two : δ (δ (W h)) = a₀*δ^[2] (j h) := (scaled_rates68 h 2).symm
    have three : δ (δ (δ (W h))) = a₀*δ^[3] (j h) := (scaled_rates68 h 3).symm
    have eq : read55 h r rb74 = 2*a₀^2 *
        (((6*((k h)⁻¹*δ^[1] (k h))^2+2*((k h)⁻¹*δ^[2] (k h)))*S74 h -
          2*((k h)⁻¹*δ^[1] (k h))*δ (δ (W h))) - δ (δ (δ (W h)))) := by
      unfold S74
      rw [three,two,one,shear h]
      rfl
    rw [eq,S74]
    have out := (r2.mul (av.pow 2)).mul
      (((((r6.mul (k1.pow 2)).add (r2.mul k2)).mul hs).sub ((r2.mul k1).mul w2)).sub w3)
    dsimp only [K2_73,W3_73] at out
    unfold s
    convert out using 1 <;> ring
  · unfold a s
    unfold F73 at t
    convert t using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
