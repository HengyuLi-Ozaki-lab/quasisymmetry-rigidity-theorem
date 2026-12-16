import FinalFastTl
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

structure Pole (h : Ready u m) (O : ValuationSubring K) : Prop where
  co : ConstantsIn O
  closed : intrinsic h=L h 3
  rank : Algebra.trdeg ℂ (intrinsic h)≤1
  ik : Reduces O (k h) 0
  iy : mass h∈O
  ny : ¬Reduces O (mass h) 0
  iu : δ (U₀ h)∈O
  ip : P h∈O
  small : Reduces O (X h-W h) 0
  out : δ (P h)∉O

theorem pole_of_derivative (rows : FieldRows h r) (closed : intrinsic h=L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1) (co : ConstantsIn O)
    (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O) (out : δ (P h)∉O) : Pole h O := by
  obtain ⟨k₀,sw,_,_,ny⟩ := Finite0an.center_of_pole r rows closed rank co ik ip iu out
  exact ⟨co,closed,rank,k₀,mass_mem_of_regular co ik ip,ny,iu,ip,sw,out⟩

theorem pred_id (h : Ready u m) : pred h=U₀ h*(2*(X h-W h)) := by
  rw [pred,du]
  unfold mass U₀
  ring

theorem pred_eq (h : Ready u m) : pred h=2*(U₀ h*X h-mass h) := by
  rw [pred,du];ring

namespace Pole
variable (p : Pole h O)
include p

theorem two : (2:K)∈O := by simpa only [map_ofNat] using p.co (2:ℂ)
theorem real (x : ℝ) : realInclusion x∈O := p.co _
theorem iu0 : U₀ h∈O := O.pow_mem (as_member p.ik) 2
theorem nz : δ (P h)≠0 := by intro e;exact p.out (e.symm ▸ O.zero_mem)
theorem inv : Reduces O (δ (P h))⁻¹ 0 :=
  (small_iff (inv_ne_zero p.nz)).mpr (by rw [inv_inv];exact p.out)

theorem sd : Reduces O (2*(X h-W h)) 0 := by
  rw [mul_comm];exact smulW1f p.small p.two

theorem sp : Reduces O (pred h) 0 := by
  rw [pred_id,mul_comm];exact smulW1f p.sd p.iu0

theorem log (x : ℝ) : U₀ h*δ (P h)/(P h-realInclusion x)∈O := by
  obtain ⟨_,gen⟩ := generator h p.closed
  obtain ⟨f,df⟩ : ∃ f, Reduces O (δ (k h^2)) f := ⟨_,Reduces.self (⟨_,p.iu⟩:O)⟩
  obtain ⟨y,my⟩ : ∃ y, Reduces O (mass h) y := ⟨_,Reduces.self (⟨_,p.iy⟩:O)⟩
  have v := Cone0ag.of_regular gen p.rank p.co p.ik df my
  have e := v.lg _ (sub_mem (P_mem h) (show realInclusion x∈intrinsic h from
    (intrinsic h).algebraMap_mem _))
  rw [map_sub,show δ (realInclusion x)=0 from Derivation.map_algebraMap δ (x:ℂ),sub_zero] at e
  exact e

theorem np (x : ℝ) : P h-realInclusion x≠0 := by
  intro e
  apply p.nz
  rw [sub_eq_zero.mp e]
  exact Derivation.map_algebraMap δ (x:ℂ)

theorem strong (x : ℝ) : Reduces O (U₀ h/(P h-realInclusion x)) 0 := by
  convert smulW1f p.inv (p.log x) using 1
  rw [←mul_div_assoc, mul_left_comm, inv_mul_cancel₀ p.nz,mul_one]

theorem lin_zero {b B : ℝ} (eq : adjusted h r b=realInclusion B) : lin m r=0 := by
  by_contra n
  let x := -B/lin m r
  let R := 2*realInclusion b*(2*(X h-W h))+
      (q68 h*realInclusion (alpha m r)-realInclusion b^2*(2*(X h-W h))*pred h)*(δ (P h))⁻¹
  have s : Reduces O R 0 := by
    apply saddW1f
    · rw [mul_comm];exact smulW1f p.sd (O.toSubring.mul_mem p.two (p.real _))
    · rw [mul_comm];exact smulW1f p.inv (O.toSubring.sub_mem
        (O.toSubring.mul_mem (c_mem h p.co) (p.real _))
        (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.pow_mem (p.real _) _)
        (as_member p.sd)) (as_member p.sp)))
  have id : realInclusion (lin m r)*(P h-realInclusion x)=U₀ h*δ (P h)*R := by
    have q : realInclusion (lin m r)*realInclusion x= -realInclusion B := by
      rw [←map_mul,show lin m r*x= -B from mul_div_cancel₀ _ n,map_neg]
    rw [adjusted_eq] at eq
    rw [mul_sub,q]
    unfold R
    rw [mul_add (U₀ h*δ (P h)),←mul_assoc _ _ (δ (P h))⁻¹,
      mul_right_comm _ _ (δ (P h))⁻¹, mul_assoc (U₀ h) (δ (P h)) (δ (P h))⁻¹,mul_inv_cancel₀ p.nz]
    rw [pred_id] at eq ⊢
    linear_combination -eq
  have v := smulW1f s (p.log x)
  rw [←mul_div_assoc, mul_comm R,←id,mul_div_cancel_right₀ _ (p.np x)] at v
  exact ((map_ne_zero (putConstant p.co)).mpr (Complex.ofReal_ne_zero.mpr n))
    ((p.co.specialize (lin m r:ℂ)).unique v)
end Pole
end QSR.Integration.Ord.AxisField.Lower.LinearTk
