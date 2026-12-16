import StrictTm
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

def MassLaw (h : Ready u m) (r : Remaining) (θ : ℝ) : Prop :=
  δ (mass h)= -2*q68 h*U₀ h+realInclusion (eta m r)*P h+realInclusion θ

theorem regular {b B₀ θ : ℝ} (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (ne : tcE m r≠0) (g : MassLaw h r θ)
    (eq : adjusted h r b=realInclusion B₀)
    (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O) :
    δ (P h)∈O := by
  by_contra out
  have z := pole_of_derivative rows closed rank co ik ip iu out
  have e : gain m r=0 :=
    (mul_eq_zero.mp (z.lin_zero eq)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ m.a_ne)) ne)
  apply z.half (θ:=θ)
  rw [show (1/2:ℝ)=eta m r by rw [eta,e,sub_zero]]
  exact g

def Family (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O →
    ∃ w t S U V₀, First h r O w t S U V₀

structure Setup (h : Ready u m) (r : Remaining) : Prop where
  rows : FieldRows h r
  closed : intrinsic h=L h 3
  rank : Algebra.trdeg ℂ (intrinsic h)≤1
  ne : tcE m r≠0
  pol : Family h r
  fin : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O →
    P h∈O ∧ δ (mass h)∈O ∧ mass h∈O ∧ δ (U₀ h)∈O

theorem realK (h : Ready u m) : conjugateK (k h)=k h :=
  conjugateK_real (g:=Pivot.k m) (fun _ => rfl)

theorem realQ (h : Ready u m) : conjugateK (q68 h)=q68 h := by
  unfold q68
  rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]

theorem realPred (h : Ready u m) : conjugateK (pred h)=pred h := by
  simp only [pred,mass,U₀,conjugateK_delta,map_pow,map_sub,map_mul,map_ofNat,
    realK,(realCoords0h h).2]

theorem realDefect (h : Ready u m) (b : ℝ) : conjugateK (defect h b)=defect h b := by
  simp only [defect,map_sub,map_mul,conjugateK_delta,realP,realPred,conjR0h]

namespace Setup
variable (s : Setup h r)
include s

theorem mass_law : ∃ θ : ℝ, MassLaw h r θ := by
  have all (O : ValuationSubring K) (co : ConstantsIn O) :
      δ (mass h)+2*q68 h*U₀ h-realInclusion (eta m r)*P h∈O := by
    by_cases ik : k h∈O
    · obtain ⟨ip,dy,_⟩ := s.fin O co ik
      have ct : (2:K)∈O := natCast_mem O.toSubring 2
      exact O.toSubring.sub_mem (O.toSubring.add_mem dy
        (O.toSubring.mul_mem (O.toSubring.mul_mem ct (c_mem h co)) (O.toSubring.pow_mem ik 2)))
        (O.toSubring.mul_mem (show realInclusion (eta m r)∈O from co _) ip)
    obtain ⟨_,_,_,_,_,e⟩ := s.pol O co ik
    exact e.mass_int
  obtain ⟨θ,e⟩ := real_of_regular (reg:=all) (by
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,U₀,realK,conjR0h,realP,
      conjugateK_delta,mass,(realCoords0h h).2,realQ])
  exact ⟨θ,by unfold MassLaw;rw [←e];ring⟩

theorem pred_finite (co : ConstantsIn O) (ik : k h∈O) : pred h∈O := by
  obtain ⟨_,_,iy,iu⟩ := s.fin O co ik
  exact O.toSubring.sub_mem iu (O.toSubring.mul_mem (show (2:K)∈O from natCast_mem O.toSubring 2) iy)

theorem slow (e : 2+gain m r=0) : ∃ c₀ : ℝ, pred h=realInclusion c₀ := by
  apply real_of_regular (realPred h)
  intro O co
  by_cases ik : k h∈O
  · exact s.pred_finite co ik
  obtain ⟨_,_,_,_,_,g⟩ := s.pol O co ik
  exact g.slope_zero e

theorem identity {b : ℝ} (hb : Speed m r b) :
    ∃ B₀ : ℝ, adjusted h r b=realInclusion B₀ := by
  apply real_of_regular
  · simp only [adjusted,energy,map_sub,map_add,map_pow,map_mul,conjugateK_delta,realP,realQ,
      U₀,realK,realDefect,conjR0h]
  intro O co
  by_cases ik : k h∈O
  · obtain ⟨ip,_,_,iu⟩ := s.fin O co ik
    exact adjusted_finite s.rows s.closed s.rank co ik ip iu b
  obtain ⟨_,_,_,_,_,g⟩ := s.pol O co ik
  exact g.at_infinity hb

theorem whole {b θ : ℝ} (hb : Speed m r b) (g : MassLaw h r θ) :
    (∀ O : ValuationSubring K, ConstantsIn O → k h∈O → δ (P h)∈O) ∧
    ∃ μ C : ℝ, defect h b=realInclusion μ ∧ energy h r=realInclusion C := by
  obtain ⟨B₀,z⟩ := s.identity hb
  have fin (O : ValuationSubring K) (co : ConstantsIn O) (ik : k h∈O) : δ (P h)∈O := by
    obtain ⟨ip,_,_,iu⟩ := s.fin O co ik
    exact regular s.rows s.closed s.rank s.ne g z co ik ip iu
  have all (O : ValuationSubring K) (co : ConstantsIn O) : defect h b∈O := by
    by_cases ik : k h∈O
    · exact O.toSubring.sub_mem (fin O co ik)
        (O.toSubring.mul_mem (show realInclusion b∈O from co _) (s.pred_finite co ik))
    obtain ⟨_,_,_,_,_,u⟩ := s.pol O co ik
    exact u.defect_mem hb
  obtain ⟨μ,j⟩ := real_of_regular (reg:=all) (realDefect h b)
  refine ⟨fin,μ,B₀+μ^2,j,?_⟩
  rw [map_add,map_pow,←z,←j,adjusted,sub_add_cancel]
end Setup
end QSR.Integration.Ord.AxisField.Lower.LinearTk
