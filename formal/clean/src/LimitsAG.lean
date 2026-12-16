import DefAG
import ProjectAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


noncomputable def Fourth (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  let H := shift h s
  let A := originA h s
  let E := originE h s
  ∀ R : K, R≠0 → x^2/R∈O → x*E/R∈O → E^2/R∈O → H/R∈O → A/R^2∈O →
    Tiny134 O (R^2) (cone x E H)

noncomputable def Escape (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  let H := shift h s
  let A := originA h s
  let E := originE h s
  H≠0 → Tiny134 O H (x^2) → Tiny134 O H (E^2) → A/H^2 ∉ O

structure Limits (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop where
  chart : Chart h O s
  projection : Projection h O s
  fourth : Fourth h O s
  escape : Escape h O s

theorem crossTiny {x e H : K} (rx : Tiny134 O H (x^2)) (re : Tiny134 O H (e^2)) :
    Tiny134 O H (x*e) := by
  by_cases nx : x=0
  · rw [nx,zero_mul,Tiny134,zero_div];exact Reduces.zero O
  by_cases ne : e=0
  · rw [ne,mul_zero,Tiny134,zero_div];exact Reduces.zero O
  unfold Tiny134 at *
  cases O.mem_or_inv_mem (x/e) with
  | inl l =>
    have w := smulW1f re l
    rw [div_mul_eq_mul_div, sq, mul_assoc, mul_div_cancel₀ _ ne, mul_comm e x] at w
    exact w
  | inr l =>
    rw [inv_div] at l
    have w := smulW1f rx l
    rw [div_mul_eq_mul_div, sq, mul_assoc, mul_div_cancel₀ _ nx] at w
    exact w

theorem escapeOf (co : ConstantsIn O) (f : Fourth h O s) : Escape h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold Escape
  intro x H A E nh rx re wa
  have z := crossTiny rx re
  have v := f H nh (as_member rx) (as_member z) (as_member re)
    (by rw [div_self nh];exact O.one_mem) wa
  have n : Reduces O (cone x E H/H^2) (-240) := by
    have eq : cone x E H/H^2 =
        -240+(6*(E^2/H)-96*(x*E/H)+256*(x^2/H))+
        (x*E/H)*(E^2/H-12*(x*E/H)+32*(x^2/H)) := by
      unfold cone
      field_simp
      ring
    rw [eq]
    have a := ((CubicI.num O 240).neg).add ((((CubicI.num O 6).mul re).sub
      ((CubicI.num O 96).mul z)).add ((CubicI.num O 256).mul rx))
    have b := Reduces.mul z (((Reduces.sub re ((CubicI.num O 12).mul z))).add
      ((CubicI.num O 32).mul rx))
    convert a.add b using 1 <;> norm_num
  have c := n.unique v
  norm_num at c

end QSR.Integration.Ord.AxisField.Lower.OriginAG
