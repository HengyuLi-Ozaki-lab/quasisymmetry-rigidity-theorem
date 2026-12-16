import Vary1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {a b l w t : ResidueField O}

theorem flowX (pa : Pair74 h O 1 1 a 0) (pb : Pair74 h O 1 1 b 0) (pl : Pair74 h O 1 1 l 0)
    (pt : Pair74 h O 1 1 t 0) (pw : Pair74 h O 1 1 w (-(w^2+a*b))) :
    Pair74 h O 1 1 (polyvar0 t w) (polyvar1 a b l t w+2*w*polyvar0 t w-a*(l-2*t)) ∧
    Pair74 h O 1 1 (polyvar1 a b l t w) (polyvar2 a b l t w+2*w*polyvar1 a b l t w+2*w*(a*(l-2*t))) ∧
    Pair74 h O 1 1 (polyvar2 a b l t w)
      (polyvar3 a b l t w+2*w*polyvar2 a b l t w-(6*w^2+2*(a*b))*(a*(l-2*t))) := by
  unfold polyvar0 polyvar1 polyvar2 polyvar3
  refine ⟨?_,?_,?_⟩
  · convert ((negPair74 (square pt)).times pw) using 1 <;> ring
  · convert ((diffs (((pa.times pb).times (square pt)).add (pa.times pl)) (((int h O 1 2).times pa).times pt)).add (((int h O 1 3).times (square pt)).times (square pw))) using 1 <;> ring
  · convert (diffs ((diffs (((((negPair74 (int h O 1 8)).times pa).times pb).times (square pt)).times pw) ((((int h O 1 4).times pa).times pl).times pw)).add ((((int h O 1 8).times pa).times pt).times pw)) ((((int h O 1 12).times (square pt)).times (square pw)).times pw)) using 1 <;> ring

theorem evolved (co : ConstantsIn O) (T : ℂ) (g : TangentT1 h O)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) w) (rt : Reduces O (torque h) (putConstant co T))
    (dw : Reduces O (δ (W h)) (-(w^2+FaceZ.constant h co)))
    (st : Reduces O (k h)⁻¹ 0)
    (v : Reduces O (correction h+(algebraMap ℂ K T)^2*W h) 0) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    let t := putConstant co T
    Reduces O (correction h) (polyvar0 t w) ∧
    Reduces O (z1 h) (polyvar1 a b l t w) ∧
    Reduces O (z2 h) (polyvar2 a b l t w) ∧
    Reduces O (z3 h) (polyvar3 a b l t w) := by
  let a := putConstant co (m.a:ℂ)
  let b := putConstant co (m.b:ℂ)
  let l := putConstant co (m.lam:ℂ)
  let t := putConstant co T
  have val (z : ℂ) : Pair74 h O 1 1 (putConstant co z) 0 := Pair74.cst co z
  have q := cp h co
  unfold FaceZ.constant at dw q
  rw [map_mul] at dw q
  obtain ⟨e0,e1,e2⟩ := flowX (val _) (val _) (val (m.lam:ℂ)) (val T) (pair h (inW h) rw dw)
  have r0 : Reduces O (correction h) (polyvar0 t w) := by
    have k := v.sub (((co.specialize T).pow 2).mul rw)
    rw [add_sub_cancel_right,zero_sub,←neg_mul] at k
    exact k
  have r := readW co st rt
  have a1 := (num O 2).mul rx
  have r1 : Reduces O (z1 h) (polyvar1 a b l t w) := by
    rw [dz1]
    convert ((nextD g (inCorr h) r0 e0).sub (a1.mul r0)).add r using 1
    dsimp only [a,b,l,t]
    push_cast
    ring
  have r2 : Reduces O (z2 h) (polyvar2 a b l t w) := by
    rw [dz2]
    convert ((nextD g (inZ1 h) r1 e1).sub (a1.mul r1)).sub (((num O 2).mul rw).mul r) using 1
    dsimp only [a,b,l,t]
    push_cast
    ring
  have r3 : Reduces O (z3 h) (polyvar3 a b l t w) := by
    rw [dz3]
    have y := ((num O 6).mul (rw.pow 2)).add ((num O 2).mul q)
    convert ((nextD g (inZ2 h) r2 e2).sub (a1.mul r2)).add (y.mul r) using 1
    dsimp only [a,b,l,t]
    push_cast
    ring
  exact ⟨r0,r1,r2,r3⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
