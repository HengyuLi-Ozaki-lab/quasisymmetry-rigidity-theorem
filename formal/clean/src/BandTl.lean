import RateTl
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

variable {S U V₀ : ℂ}

def Speed (m : Mark Ω B Ψ) (r : Remaining) (b : ℝ) : Prop :=
  b*(2+gain m r)=2*(m.a*m.b)

noncomputable def defect (h : Ready u m) (b : ℝ) := δ (P h)-realInclusion b*pred h
noncomputable def energy (h : Ready u m) (r : Remaining) :=
    δ (P h)^2+q68 h*realInclusion (alpha m r)*U₀ h-realInclusion (lin m r)*P h

namespace First
variable (g : First h r O w t S U V₀)
include g

theorem peak_sq : c (peak m t)^2=realInclusion (alpha m r) := by
  rw [←map_pow,g.facts.2.2.1];rfl

theorem peak_ne : c (peak m t)≠0 := by
  apply (map_ne_zero (algebraMap ℂ K)).mpr
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr m.a_ne)) g.site.nt

theorem transc : Transcendental ℂ (P h) := by
  intro bad
  haveI := IntermediateField.isAlgebraic_adjoin_simple bad.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin ℂ {P h})
  have mP := IntermediateField.mem_adjoin_simple_self ℂ (P h)
  rw [eq] at mP
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp mP
  have a := g.rest_mem
  unfold rest at a
  rw [←hx] at a
  have b := O.toSubring.sub_mem (g.site.co x) a
  change algebraMap ℂ K x-(algebraMap ℂ K x-c (peak m t)*k h)∈O at b
  rw [sub_sub_cancel] at b
  have v : (c (peak m t))⁻¹∈O := by rw [c,←map_inv₀];exact g.site.co _
  have j := O.toSubring.mul_mem v b
  rw [inv_mul_cancel_left₀ g.peak_ne] at j
  exact g.site.st.base.out j

theorem slope_zero (h₀ : 2+gain m r=0) : pred h∈O := by
  have a : (gain m r:ℂ)= -2 := by
    have v := congrArg Complex.ofReal h₀
    push_cast at v;linear_combination v
  have u : U=S := by
    have z := g.law
    rw [a] at z
    apply mul_right_cancel₀ g.site.nw
    rw [z,g.sh,div_mul_cancel₀ _ g.site.nw];ring
  simpa only [u,sub_self,mul_zero,zero_mul,sub_zero] using g.pred_mem

theorem defect_mem {b : ℝ} (hb : Speed m r b) : defect h b∈O := by
  have e : (b:ℂ)*2*(U-S)=w*peak m t := by
    have a := congrArg Complex.ofReal hb
    change ((b*(2+gain m r):ℝ):ℂ)=((2*(m.a*m.b):ℝ):ℂ) at a
    push_cast at a
    have s : S*w= -2*(m.a:ℂ)*t := by rw [g.sh,div_mul_cancel₀ _ g.site.nw]
    apply mul_right_cancel₀ g.site.nw
    unfold peak
    linear_combination 2*(b:ℂ)*g.law-2*(b:ℂ)*s+2*(m.a:ℂ)*t*a+
      4*(m.a:ℂ)*t*g.site.sq
  have h0 := congrArg c e
  simp only [c,map_mul,map_sub,map_ofNat] at h0
  have v := O.toSubring.add_mem (as_member (g.gain_v.residue g.site.tangent))
    (O.toSubring.mul_mem (show c (peak m t)∈O from g.site.co _) (show c U∈O from g.site.co _))
  have w1 : realInclusion b ∈ O := g.site.co _
  convert O.toSubring.sub_mem v (O.toSubring.mul_mem w1 g.pred_mem) using 1
  unfold defect
  change realInclusion b*2*(c U-c S)=c w*c (peak m t) at h0
  linear_combination -k h*h0

theorem energy_mem : energy h r∈O := by
  have co := g.site.co
  let z := δ (P h)-c w*c (peak m t)*k h-c (peak m t)*c U
  have z1 : k h*z∈O := g.gain_v
  have z0 : z∈O := as_member (g.gain_v.residue g.site.tangent)
  have ip : c (peak m t)∈O := co _
  have iw : c w∈O := co _
  have iu : c U∈O := co _
  have l : realInclusion (lin m r)∈O := co _
  have a := O.toSubring.pow_mem (O.toSubring.add_mem z0 (O.toSubring.mul_mem ip iu)) 2
  have two : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  have b := O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem two iw) ip) z1
  have t₀ : 2*c w*c (peak m t)*c U=realInclusion (lin m r) := by
    have j := congrArg c g.facts.2.2.2.1
    simp only [c,map_mul,map_ofNat] at j
    exact j
  convert O.toSubring.sub_mem (O.toSubring.add_mem a b)
    (O.toSubring.mul_mem l g.rest_mem) using 1
  unfold energy rest U₀
  dsimp only [z]
  rw [←g.peak_sq,←neg_eq_iff_eq_neg.mpr g.squareW,←t₀]
  ring

end First
end QSR.Integration.Ord.AxisField.Lower.LinearTk
