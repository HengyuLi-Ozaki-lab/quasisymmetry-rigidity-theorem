import Assembly98

/-! The leading flow and its two product constraints. All derivatives use
the same actual pole and the same weighted operator. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6600000
set_option maxRecDepth 14000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}

theorem flow99 (h : Ready u₀ m) {O : ValuationSubring K} {η : K}
    (co : ConstantsIn O) (g : Tangent69 h O η) {d t v u G V U : ResidueField O}
    (nd : d ≠ 0)
    (dt : Pair74 h O η 1 t (d*(u-t^2-(v-1)*t)))
    (dv : Pair74 h O η 1 v (d*(V-(1+2*(v-1))*v)))
    (du : Pair74 h O η 1 u (d*(U-(t+2*(v-1))*u)))
    (dg : Pair74 h O η 1 G (d*(-(v-1+t)*G)))
    (p : v+2*t+u+G=0) (e : V-U+v*t-u+G*v=0) (f : U+V*t+2*v*u=0) :
    let B := v+t+G
    let P := v-1
    Pair74 h O η 1 t (d*(-(1+t)*B+t*G)) ∧
    Pair74 h O η 1 B (d*(-(1+t+2*P)*B)) ∧
    P*(2*B+G*t+2*t*(t+1))=0 ∧ G*P*(B+t)=0 := by
  intro B P
  letI : CharZero (ResidueField O) := co.characteristic
  -- Differentiate p before eliminating the two third-order jets.
  have raw := ((dv.add (dt.num 2)).add du).add dg
  simp only [Nat.cast_ofNat] at raw
  have dp : V-(1+2*(v-1))*v + 2*(u-t^2-(v-1)*t) +
      (U-(t+2*(v-1))*u) + (-(v-1+t)*G) = 0 := by
    apply mul_left_cancel₀ nd
    linear_combination raw.zero g p
  have t' : Pair74 h O η 1 t (d*(-(1+t)*B+t*G)) := by
    convert dt using 1
    dsimp only [B]
    linear_combination -d*p
  have B' : Pair74 h O η 1 B (d*(-(1+t+2*P)*B)) := by
    convert (dv.add dt).add dg using 1
    dsimp only [B,P]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ResidueField O) ≠ 0)
    linear_combination -d*dp - d*e - d*(t+2*v-1)*p
  let M := 2*B+G*t+2*t*(t+1)
  have j : P*M=0 := by
    dsimp only [M,B,P]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ResidueField O) ≠ 0)
    linear_combination (1+t)*dp + (t-1)*e + (t^2+2*t*v-2*t+6*v-5)*p - 2*f
  refine ⟨t',B',j,?_⟩
  -- Differentiate the product as a whole, including the intersection P = M = 0.
  have one : Pair74 h O η 1 1 0 := by
    simpa only [map_one] using Pair74.cst (h:=h) (η:=η) co 1
  have P' : Pair74 h O η 1 P (d*(-(2*B-G)*P)) := by
    have q := dv.add (negPair74 one)
    rw [← sub_eq_add_neg,neg_zero,add_zero] at q
    convert q using 1
    dsimp only [P,B]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ResidueField O) ≠ 0)
    linear_combination -d*dp - d*e - d*(t+2*v-3)*p
  have M' : Pair74 h O η 1 M (d*(-(2*B-2*G)*M-G*(B+t))) := by
    have q := ((B'.num 2).add (dg.times t')).add ((t'.num 2).times (t'.add one))
    simp only [Nat.cast_ofNat] at q
    convert q using 1
    dsimp only [M,B,P]
    ring
  have dj := (P'.times M').zero g j
  apply mul_left_cancel₀ nd
  linear_combination -dj - d*(4*B-3*G)*j

end QSR.Integration.Ord.AxisField.Lower
