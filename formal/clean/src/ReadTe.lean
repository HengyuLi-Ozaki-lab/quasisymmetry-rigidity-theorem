import ScaleTe
import PivotTe
import LiftTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


open FastGe FastGf
variable {r : Remaining}

open FastGe.Up

variable {ρ E ξ : ℂ}
theorem Site.nonzeroSlot (g : Site h r O w x t ρ E ξ) (a : Slot h O w x t)
    (v : a.U≠0 ∨ a.T≠0) : t*a.U*w/(m.a:ℂ)≠0 ∨ a.T*w^2/(m.a:ℂ)≠0 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  rcases v with v|v
  · exact .inl (div_ne_zero (mul_ne_zero (mul_ne_zero g.nt v) g.nw) na)
  · exact .inr (div_ne_zero (mul_ne_zero v (pow_ne_zero _ g.nw)) na)

theorem fixTwofracSlot (s : Two h r O w x t) (g : Slot h O w x t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) ruleTwofrac := by
  obtain ⟨b,p,q⟩ := s.parameters
  intro j
  unfold ruleTwofrac
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((0:ℕ):ℂ)=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((2:ℕ):ℂ) / ((3:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change ((-((2:ℕ):ℂ)) - (((w ^ 2) * (r.p₂ 2:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm

theorem shiftedTwoFracR (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : k h^2*source h r rowR∈O) :
    ((((-4) * (g.d - 3)) * ((((-9) * (t*g.U*w/(m.a:ℂ))) + ((12 * (g.T*w^2/(m.a:ℂ))) * g.d)) - (10 * (g.T*w^2/(m.a:ℂ))))) / 3) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracR diffTwoFracR remTwoFracR (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracR checkTwoFracR
  change ((((-((4:ℕ):ℂ)) * (g.d - ((3:ℕ):ℂ))) * ((((-((9:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) + ((((12:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((10:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((3:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

theorem shiftedTwoFracH (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : k h^2*source h r rowH∈O) :
    ((4 * (((((((-27) * (t*g.U*w/(m.a:ℂ))) * g.d) - (9 * (t*g.U*w/(m.a:ℂ)))) + ((21 * (g.T*w^2/(m.a:ℂ))) * (g.d ^ 2))) - ((11 * (g.T*w^2/(m.a:ℂ))) * g.d)) + (4 * (g.T*w^2/(m.a:ℂ))))) / 3) = 0 := by
  have v := (g.zeros r nw ok rowH tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracH diffTwoFracH remTwoFracH (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracH checkTwoFracH
  change ((((4:ℕ):ℂ) * (((((((-((27:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) * g.d) - (((9:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((21:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((11:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((4:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((3:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

theorem shiftedTwoFracJ (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleTwofrac) (e : t^2=(-1))
    (tiny : k h^2*source h r rowJ∈O) :
    ((-4) * ((((((((((-27) * (cb m r w)) * (t*g.U*w/(m.a:ℂ))) + (((36 * (cb m r w)) * (g.T*w^2/(m.a:ℂ))) * g.d)) - ((30 * (cb m r w)) * (g.T*w^2/(m.a:ℂ)))) + ((36 * (t*g.U*w/(m.a:ℂ))) * g.d)) + (36 * (t*g.U*w/(m.a:ℂ)))) + ((12 * (g.T*w^2/(m.a:ℂ))) * (g.d ^ 2))) - ((20 * (g.T*w^2/(m.a:ℂ))) * g.d)) - (80 * (g.T*w^2/(m.a:ℂ))))) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).2
  have red := revised_zero (g.nz r nw) v normTwoFracJ diffTwoFracJ remTwoFracJ (by
    change ((t ^ 2) + ((1:ℕ):ℂ)) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprTwoFracJ checkTwoFracJ
  change ((-((4:ℕ):ℂ)) * ((((((((((-((27:ℕ):ℂ)) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * (((t * g.U) * w) / (m.a:ℂ))) + (((((36:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - ((((30:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) + ((((36:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d)) + (((36:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((12:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((20:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((80:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ)))))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z


theorem twoSecond (s : Two h r O w x t) (rows : FieldRows h r) {U V : ℂ}
    (sw : orderOne h O (devTe h (W h) w (-2*(m.a:ℂ)*t/((2-(2/3))*w))))
    (rx : Reduces O (k h*(X h-c x)) (putConstant s.co U))
    (rt : Reduces O (k h*(torque h/k h-c t)) (putConstant s.co V)) :
    orderOne h O (devTe h (X h) x U) ∧ orderOne h O (devTe h (torque h/k h) t V) := by
  by_contra nn
  obtain ⟨g,q,e,z,d,p,b,v⟩ := s.tangent.zoom s.scale sw rx rt nn
  have mt := as_member s.st.rt
  have ok := fixTwofracSlot s g e z
  have ny : g.d≠3 := by
    have he : g.d=(((q+1)*(2/3):ℚ):ℂ) := by push_cast;exact d
    rw [he]
    exact_mod_cast (by linarith : (q+1)*(2/3)≠3)
  exact twoPivot ny (shiftedTwoFracR r g s.nw ok s.e (rowR_square r rows s.st.base mt))
    (shiftedTwoFracH r g s.nw ok s.e (rowH_square r rows s.st.base mt))
    (shiftedTwoFracJ r g s.nw ok s.e (rowJ_square r rows s.st.base mt)) (s.nonzeroSlot g v)

theorem fixSevenfracSlot (s : Seven h r O w x t) (g : Slot h O w x t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) ruleSevenfrac := by
  obtain ⟨b,p,q⟩ := s.parameters
  intro j
  unfold ruleSevenfrac
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((0:ℕ):ℂ)=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((7:ℕ):ℂ) / ((16:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change ((((59:ℕ):ℂ) / ((64:ℕ):ℂ)) - (((w ^ 2) * (r.p₂ 2:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm

theorem shiftedSevenFracR (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : k h^2*source h r rowR∈O) :
    (((g.d - 3) * ((((-72) * (t*g.U*w/(m.a:ℂ))) + ((8 * (g.T*w^2/(m.a:ℂ))) * g.d)) - (3 * (g.T*w^2/(m.a:ℂ))))) / 16) = 0 := by
  have v := (g.zeros r nw ok rowR tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracR diffSevenFracR remSevenFracR (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracR checkSevenFracR
  change (((g.d - ((3:ℕ):ℂ)) * ((((-((72:ℕ):ℂ)) * (((t * g.U) * w) / (m.a:ℂ))) + ((((8:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - (((3:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((16:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

theorem shiftedSevenFracH (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : k h^2*source h r rowH∈O) :
    ((-((((((96 * (t*g.U*w/(m.a:ℂ))) * g.d) + (648 * (t*g.U*w/(m.a:ℂ)))) + ((160 * (g.T*w^2/(m.a:ℂ))) * (g.d ^ 2))) - ((132 * (g.T*w^2/(m.a:ℂ))) * g.d)) + (9 * (g.T*w^2/(m.a:ℂ))))) / 32) = 0 := by
  have v := (g.zeros r nw ok rowH tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracH diffSevenFracH remSevenFracH (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracH checkSevenFracH
  change ((-((((((((96:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d) + (((648:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((160:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) - ((((132:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((9:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((32:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z

theorem shiftedSevenFracJ (r : Remaining) (g : Slot h O w x t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) ruleSevenfrac) (e : t^2=(1 / 32))
    (tiny : k h^2*source h r rowJ∈O) :
    ((3 * ((((((((((-3456) * (cb m r w)) * (t*g.U*w/(m.a:ℂ))) + (((384 * (cb m r w)) * (g.T*w^2/(m.a:ℂ))) * g.d)) - ((144 * (cb m r w)) * (g.T*w^2/(m.a:ℂ)))) + ((1440 * (t*g.U*w/(m.a:ℂ))) * g.d)) - (22584 * (t*g.U*w/(m.a:ℂ)))) + ((128 * (g.T*w^2/(m.a:ℂ))) * (g.d ^ 2))) + ((1620 * (g.T*w^2/(m.a:ℂ))) * g.d)) + (705 * (g.T*w^2/(m.a:ℂ))))) / 256) = 0 := by
  have v := (g.zeros r nw ok rowJ tiny).2
  have red := revised_zero (g.nz r nw) v normSevenFracJ diffSevenFracJ remSevenFracJ (by
    change ((t ^ 2) - (((1:ℕ):ℂ) / ((32:ℕ):ℂ))) = 0
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,e]
    <;> norm_num)
  have z := inferred (g.nz r nw) red exprSevenFracJ checkSevenFracJ
  change ((((3:ℕ):ℂ) * ((((((((((-((3456:ℕ):ℂ)) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * (((t * g.U) * w) / (m.a:ℂ))) + (((((384:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) - ((((144:ℕ):ℂ) * (((((m.a:ℂ) * (m.lam:ℂ)) - (((2:ℕ):ℂ) * (r.p₂ 2:ℂ))) * (w ^ 2)) / ((m.a:ℂ) ^ 2))) * ((g.T * (w ^ 2)) / (m.a:ℂ)))) + ((((1440:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ))) * g.d)) - (((22584:ℕ):ℂ) * (((t * g.U) * w) / (m.a:ℂ)))) + ((((128:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * (g.d ^ 2))) + ((((1620:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))) * g.d)) + (((705:ℕ):ℂ) * ((g.T * (w ^ 2)) / (m.a:ℂ))))) / ((256:ℕ):ℂ))=0 at z
  simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at z
  exact z


theorem sevenSecond (s : Seven h r O w x t) (rows : FieldRows h r) {U V : ℂ}
    (sw : orderOne h O (devTe h (W h) w (-2*(m.a:ℂ)*t/((2-(7/16))*w))))
    (rx : Reduces O (k h*(X h-c x)) (putConstant s.co U))
    (rt : Reduces O (k h*(torque h/k h-c t)) (putConstant s.co V)) :
    orderOne h O (devTe h (X h) x U) ∧ orderOne h O (devTe h (torque h/k h) t V) := by
  by_contra nn
  obtain ⟨g,q,e,z,d,p,b,v⟩ := s.tangent.zoom s.scale sw rx rt nn
  have mt := as_member s.st.rt
  have ok := fixSevenfracSlot s g e z
  have ny : g.d≠3 := by
    have he : g.d=(((q+1)*(7/16):ℚ):ℂ) := by push_cast;exact d
    rw [he]
    exact_mod_cast (by linarith : (q+1)*(7/16)≠3)
  exact sevenPivot ny (shiftedSevenFracR r g s.nw ok s.e (rowR_square r rows s.st.base mt))
    (shiftedSevenFracH r g s.nw ok s.e (rowH_square r rows s.st.base mt))
    (shiftedSevenFracJ r g s.nw ok s.e (rowJ_square r rows s.st.base mt)) (s.nonzeroSlot g v)


end QSR.Integration.Ord.AxisField.Lower.FastTc
