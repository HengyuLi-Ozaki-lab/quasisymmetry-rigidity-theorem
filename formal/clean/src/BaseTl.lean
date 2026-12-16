import GrowthTe
import FinalFastTk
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
noncomputable def alpha (m : Mark Ω B Ψ) (r : Remaining) := 16*tcE m r*m.a^2
noncomputable def lin (m : Mark Ω B Ψ) (r : Remaining) := -8*m.a^2*tcE m r*gain m r
noncomputable def pred (h : Ready u m) := δ (U₀ h)-2*mass h
noncomputable def cut (h : Ready u m) (v : K) (b : ℂ) := k h*(v-c b)
noncomputable def peak (m : Mark Ω B Ψ) (t : ℂ) := -4*(m.a:ℂ)*t
noncomputable def rest (h : Ready u m) (t : ℂ) := P h-c (peak m t)*k h

namespace First
variable (g : First h r O w t S U V₀)
include g
theorem facts :
    2*w*S=peak m t ∧
    2*w*U+w*S=(eta m r:ℂ)*peak m t ∧
    (peak m t)^2=(alpha m r:ℂ) ∧
    2*w*peak m t*U=(lin m r:ℂ) ∧
    2*peak m t*(U-S)+2*w*m.a*(m.lam-2*V₀)-4*S*m.a*t=peak m t*U := by
  have b : w*S= -2*(m.a:ℂ)*t := by rw [g.sh,mul_div_cancel₀ _ g.site.nw]
  have e : 2*w*S=peak m t := by unfold peak;linear_combination 2*b
  refine ⟨e,?_,?_,?_,?_⟩
  · unfold peak eta
    push_cast
    linear_combination 2*g.law+b
  · unfold peak alpha
    push_cast
    linear_combination 16*(m.a:ℂ)^2*g.ts
  · unfold peak lin
    push_cast
    linear_combination -8*(m.a:ℂ)*t*g.law-8*(m.a:ℂ)^2*(gain m r:ℂ)*g.ts
  · apply mul_left_cancel₀ g.site.nw
    unfold peak
    linear_combination -2*(m.a:ℂ)*g.ric+4*(m.a:ℂ)*t*b

theorem squareW : c w^2= -q68 h := by
  unfold c q68
  rw [←map_pow,g.site.sq,map_mul,map_neg,neg_mul]

theorem shifts :
    orderOne h O (cut h (W h) w-c S) ∧
    orderOne h O (cut h (X h) w-c U) ∧
    orderOne h O (cut h (torque h/k h) t-c V₀) := by
  have a (v : K) (a b : ℂ) (m : k h^2*(v-c a-c b*(k h)⁻¹)∈O) :
      orderOne h O (cut h v a-c b) := by
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    unfold orderOne cut
    convert m using 1
    field_simp;ring
  exact ⟨a _ _ _ g.sw, a _ _ _ g.sx, a _ _ _ g.st⟩

theorem regular :
    cut h (W h) w∈O ∧ cut h (X h) w∈O ∧ cut h (torque h/k h) t∈O := by
  have a (v : K) (a : ℂ) (z : orderOne h O (v-c a)) : v∈O := by
    have e := O.toSubring.add_mem (as_member (z.residue g.site.tangent)) (g.site.co a)
    change v-c a+c a∈O at e
    rwa [sub_add_cancel] at e
  obtain ⟨s,x,t⟩ := g.shifts
  exact ⟨a _ _ s, a _ _ x, a _ _ t⟩

theorem rest_mem : rest h t ∈ O := by
  have co := g.site.co
  have eq : 2*c w*c S=c (peak m t) := by
    rw [←g.facts.1];unfold c;rw [map_mul,map_mul,map_ofNat]
  have sm := O.toSubring.mul_mem (show c (2*w)∈O from co (2*w)) (show k h*(cut h (W h) w-c S)∈O from g.shifts.1)
  have a := O.toSubring.add_mem sm (O.toSubring.pow_mem g.regular.1 2)
  have rem := O.toSubring.mul_mem (O.toSubring.pow_mem (show realInclusion m.a∈O from co _) 2)
    (O.toSubring.pow_mem (as_member g.site.eta) 2)
  convert O.toSubring.add_mem a rem using 1
  unfold rest
  rw [P_expand,←neg_eq_iff_eq_neg.mpr g.squareW,←eq,show c (2*w)=2*c w by unfold c;rw [map_mul,map_ofNat]]
  unfold cut U₀
  rw [div_eq_mul_inv,inv_pow];ring

theorem pred_mem : pred h-2*(c U-c S)*k h∈O := by
  have e := O.toSubring.sub_mem (show k h*(cut h (X h) w-c U)∈O from g.shifts.2.1)
    (show k h*(cut h (W h) w-c S)∈O from g.shifts.1)
  have two : (2:K)∈O := by simpa only [map_ofNat] using g.site.co (2:ℂ)
  convert O.toSubring.mul_mem two e using 1
  unfold pred
  rw [du];unfold mass U₀ cut;ring

end First
end QSR.Integration.Ord.AxisField.Lower.LinearTk
