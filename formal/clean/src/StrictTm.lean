import PoleTm
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}

namespace Pole
variable (p : Pole h O)
include p

theorem leading : ¬Reduces O (U₀ h*X h) 0 := by
  intro e
  have v := smulW1f p.small p.iu0
  apply p.ny
  convert e.sub v using 1
  · unfold mass U₀;ring
  · ring

theorem nonflat (x : K) (mx : x∈intrinsic h) (nx : x≠0) (sx : Reduces O x 0)
    (bad : Reduces O (U₀ h*δ x/x) 0) : False := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nu : U₀ h≠0 := pow_ne_zero 2 nk
  have n : X h≠0 := by
    intro e;apply p.leading;rw [e,mul_zero];exact Reduces.zero O
  have iv : (U₀ h*X h)⁻¹∈O := by
    by_contra e
    exact p.leading ((small_iff (mul_ne_zero nu n)).mpr e)
  let μ := -(X h)⁻¹
  have l : Reduces O (μ*δ x/x) 0 := by
    convert smulW1f bad (O.toSubring.neg_mem iv) using 1
    dsimp only [μ];rw [mul_inv];field_simp;ring
  obtain ⟨_,gen⟩ := generator h p.closed
  have mk : (k h)⁻¹∈intrinsic h := inv_mem (intrinsic_jets h 0).1
  have out := (small_iff nk).mp p.ik
  have reg : μ*δ ((k h)⁻¹)/(k h)⁻¹∈O := by
    have e : μ*δ ((k h)⁻¹)/(k h)⁻¹= -(μ*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X];field_simp;ring
    rw [e,show μ= -(X h)⁻¹ from rfl,neg_mul,neg_neg,inv_mul_cancel₀ n]
    exact O.one_mem
  obtain ⟨lg,still⟩ := pole_clockW0 gen p.rank p.co mk out reg
  have fin := pole_finiteW0 gen p.rank p.co mk out
  have inc0 (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact p.co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (μ * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (μ*δ ((k h)⁻¹)⁻¹/(k h)⁻¹⁻¹) (-1) := by
    rw [inv_inv,mul_div_assoc]
    change Reduces O (-(X h)⁻¹*X h) (-1)
    rw [neg_mul,inv_mul_cancel₀ n]
    exact (Reduces.one O).neg
  have z := posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero (inv_ne_zero nk))
    (by rw [inv_inv];exact p.ik) rfl de lg still dt mx nx sx l)
  exact nonzeroIW1i z (neg_zero)

theorem half {θ : ℝ}
    (e : δ (mass h)= -2*q68 h*U₀ h+realInclusion (1/2)*P h+realInclusion θ) : False := by
  let z := P h-realInclusion (2*θ)
  have mz : z∈intrinsic h := sub_mem (P_mem h) ((intrinsic h).algebraMap_mem _)
  have nz : z≠0 := p.np _
  have iz : z∈O := O.toSubring.sub_mem p.ip (p.real _)
  have dz : δ z=δ (P h) := by
    rw [show z=P h-realInclusion (2*θ) from rfl,map_sub,
      show δ (realInclusion (2*θ))=0 from Derivation.map_algebraMap δ (↑(2*θ):ℂ),sub_zero]
  have c : U₀ h*δ (P h)= -mass h*z-pred h*(P h-2*q68 h*U₀ h) := by
    have q := Finite0an.conicRate h
    rw [e,map_div₀,map_one,map_ofNat] at q
    dsimp only [z,pred]
    rw [map_mul,map_ofNat]
    linear_combination -q
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  apply p.nonflat (k h*z) (mul_mem (intrinsic_jets h 0).1 mz) (mul_ne_zero nk nz) (smulW1f p.ik iz)
  have m : P h-2*q68 h*U₀ h∈O := O.toSubring.sub_mem p.ip
    (O.toSubring.mul_mem (O.toSubring.mul_mem p.two (c_mem h p.co)) p.iu0)
  have x := smulW1f p.small p.iu0
  have y := smulW1f (p.strong (2*θ)) (O.toSubring.mul_mem (as_member p.sd) m)
  have id : U₀ h*δ (k h*z)/(k h*z) =
      (X h-W h)*U₀ h - U₀ h/z*(2*(X h-W h)*(P h-2*q68 h*U₀ h)) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dz,
      show δ (k h)=X h*k h by unfold X;exact (div_mul_cancel₀ _ nk).symm]
    rw [pred_id,show mass h=U₀ h*W h from rfl] at c
    field_simp
    linear_combination k h*z*c
  rw [id]
  simpa only [sub_self] using x.sub y

end Pole
end QSR.Integration.Ord.AxisField.Lower.LinearTk
