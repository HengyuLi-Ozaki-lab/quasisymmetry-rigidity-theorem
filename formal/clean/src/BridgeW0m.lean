import LinEqW0m
import ExpandLeftW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f


theorem bridgeW0m {O : ValuationSubring K} {a c l B X E F G Z M J N I t C T0 T1 T2 T3 : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mC : C∈O)
    (mB : B∈O) (mX : X∈O) (mE : E∈O) (mF : F∈O) (mG : G∈O) (mZ : Z∈O)
    (ti : Reduces O I 0) (tt : Reduces O t 0)
    (mi0 : T0∈O) (mi1 : T1∈O) (mi2 : T2∈O) (mi3 : T3∈O) (hc : C^2= -4*a^2)
    (jets :
      let c1 := t^3*Z-I*(c*t^2)
      let c2 := t^3*(M-2*X*Z)-2*B*c1
      let c3 := t^3*(J-4*X*M+(4*X^2-2*E)*Z)+4*B^2*c1-2*I*c1^2-2*B*c2
      Z=C*(X-B)+I*(I*T0+t^3*a^2) ∧
      M=C*(E+B^2)+I*(I*T1-C*c1-2*a^2*X*t^3) ∧
      J=C*(F-2*B^3)+I*(I*T2-C*c2+a^2*(4*X^2-2*E)*t^3) ∧
      N=C*(G+6*B^4)+I*(I*T3-C*c3+a^2*(-8*X^3+12*X*E-2*F)*t^3)) :
    ∃ i1 i2 i3 err : K, Reduces O (i1-T1) 0 ∧ Reduces O (i2-T2) 0 ∧
      Reduces O (i3-T3) 0 ∧ Reduces O err 0 ∧
      gDeepW0m a B X E F G Z M J N + I*t*gLeftW0m a l B X E F G Z M J N +
        I*t^3*gRightW0m a B X E F G Z M J N =
      I^2*(linearW0m a C B X E F G T0 i1 i2 i3 + err) := by
  let y0 := C*(X-B)
  let y1 := C*(E+B^2)
  let y2 := C*(F-2*B^3)
  let b1 := y0
  let b2 := y1-2*X*y0-2*B*b1
  let b3 := y2-4*X*y1+(4*X^2-2*E)*y0+4*B^2*b1-2*B*b2
  let c1 := t^3*Z-I*(c*t^2)
  let c2 := t^3*(M-2*X*Z)-2*B*c1
  let c3 := t^3*(J-4*X*M+(4*X^2-2*E)*Z)+4*B^2*c1-2*I*c1^2-2*B*c2
  let d0 := I*T0+t^3*a^2
  let d1 := I*T1-C*c1-2*a^2*X*t^3
  let d2 := I*T2-C*c2+a^2*(4*X^2-2*E)*t^3
  let d3 := I*T3-C*c3+a^2*(-8*X^3+12*X*E-2*F)*t^3
  obtain ⟨(z0 : Z=C*(X-B)+I*d0),(z1 : M=C*(E+B^2)+I*d1),
    (z2 : J=C*(F-2*B^3)+I*d2),(z3 : N=C*(G+6*B^4)+I*d3)⟩ := jets
  let u1 := t^3*d0-c*t^2
  let u2 := t^3*(d1-2*X*d0)-2*B*u1
  let u3 := t^3*(d2-4*X*d1+(4*X^2-2*E)*d0)+4*B^2*u1-2*c1^2-2*B*u2
  let i1 := T1-C*u1
  let i2 := T2-C*u2
  let i3 := T3-C*u3
  have h1 : c1=t^3*b1+I*u1 := by
    unfold c1 u1 b1 y0
    rw [z0]
    ring
  have h2 : c2=t^3*b2+I*u2 := by
    unfold c2 u2 b2 y1 y0
    rw [z1,z0,h1]
    ring
  have h3 : c3=t^3*b3+I*u3 := by
    unfold c3 u3 b3 y2 y1 y0
    rw [z2,z1,z0,h2,h1]
    ring
  have dd1 : d1=I*i1+t^3*(-C*b1-2*a^2*X) := by unfold d1 i1; rw [h1];ring
  have dd2 : d2=I*i2+t^3*(-C*b2+a^2*(4*X^2-2*E)) := by unfold d2 i2; rw [h2];ring
  have dd3 : d3=I*i3+t^3*(-C*b3+a^2*(-8*X^3+12*X*E-2*F)) := by unfold d3 i3; rw [h3];ring
  have lin : linearW0m a C B X E F G d0 d1 d2 d3 + t^3*baseW0m a C B X E F G =
      I*linearW0m a C B X E F G T0 i1 i2 i3 := by
    rw [dd1,dd2,dd3]
    exact linearBridgeW0m a C B X E F G I t T0 i1 i2 i3 hc
  have ti2 : Reduces O (t^2) 0 := by simpa using tt.pow 2
  have ti3 : Reduces O (t^3) 0 := by simpa using tt.pow 3
  have tiny {x y : K} (mx : x∈O) (sy : Reduces O y 0) : Reduces O (x*y) 0 := by
    rw [mul_comm];exact smulW1f sy mx
  have v2 : (2:K)∈O := natCast_mem O.toSubring 2
  have v4 : (4:K)∈O := natCast_mem O.toSubring 4
  have v8 : (8:K)∈O := natCast_mem O.toSubring 8
  have v12 : (12:K)∈O := natCast_mem O.toSubring 12
  have t1 : Reduces O c1 0 := ssubW1f (smulW1f ti3 mZ) (smulW1f ti
    (O.toSubring.mul_mem mc (as_member ti2)))
  have dz : Reduces O d0 0 := saddW1f (smulW1f ti mi0) (smulW1f ti3 (O.pow_mem ma 2))
  have real1 : Reduces O u1 0 := ssubW1f (smulW1f ti3 (as_member dz)) (tiny mc ti2)
  have step {u T : K} (sm : Reduces O u 0) : Reduces O ((T-C*u)-T) 0 := by
    rw [show T-C*u-T= -(C*u) by ring]
    simpa only [neg_zero] using (tiny mC sm).neg
  have di1 : Reduces O (i1-T1) 0 := step real1
  have dM : Reduces O d1 0 := ssubW1f (ssubW1f (smulW1f ti mi1) (tiny mC t1))
    (tiny (O.toSubring.mul_mem (O.toSubring.mul_mem v2 (O.pow_mem ma 2)) mX) ti3)
  have real2 : Reduces O u2 0 := ssubW1f
    (smulW1f ti3 (O.toSubring.sub_mem (as_member dM)
      (O.toSubring.mul_mem (O.toSubring.mul_mem v2 mX) (as_member dz))))
    (tiny (O.toSubring.mul_mem v2 mB) real1)
  have di2 : Reduces O (i2-T2) 0 := step real2
  have t2 : Reduces O c2 0 := by
    change Reduces O (t^3*(M-2*X*Z)-2*B*c1) 0
    have mM : M∈O := by
      rw [z1]
      exact O.toSubring.add_mem
        (O.toSubring.mul_mem mC (O.toSubring.add_mem mE (O.pow_mem mB 2)))
        (O.toSubring.mul_mem (as_member ti) (as_member dM))
    exact ssubW1f (smulW1f ti3 (O.toSubring.sub_mem mM
      (O.toSubring.mul_mem (O.toSubring.mul_mem v2 mX) mZ))) (tiny (O.toSubring.mul_mem v2 mB) t1)
  have mxq := O.toSubring.sub_mem (O.toSubring.mul_mem v4 (O.pow_mem mX 2)) (O.toSubring.mul_mem v2 mE)
  have dJ : Reduces O d2 0 := saddW1f (ssubW1f (smulW1f ti mi2) (tiny mC t2))
    (tiny (O.toSubring.mul_mem (O.pow_mem ma 2) mxq) ti3)
  have real3 : Reduces O u3 0 := by
    have t4 : Reduces O (2*c1^2) 0 := tiny v2 (by simpa using t1.pow 2)
    exact ssubW1f (ssubW1f (saddW1f
      (smulW1f ti3 (O.toSubring.add_mem (O.toSubring.sub_mem (as_member dJ)
        (O.toSubring.mul_mem (O.toSubring.mul_mem v4 mX) (as_member dM)))
        (O.toSubring.mul_mem mxq (as_member dz))))
      (tiny (O.toSubring.mul_mem v4 (O.pow_mem mB 2)) real1)) t4)
      (tiny (O.toSubring.mul_mem v2 mB) real2)
  have di3 : Reduces O (i3-T3) 0 := step real3
  have dN : Reduces O d3 0 := by
    have mb1 := O.toSubring.mul_mem mC (O.toSubring.sub_mem mX mB)
    have mb2 : b2∈O := O.toSubring.sub_mem (O.toSubring.sub_mem
      (O.toSubring.mul_mem mC (O.toSubring.add_mem mE (O.pow_mem mB 2)))
      (O.toSubring.mul_mem (O.toSubring.mul_mem v2 mX) mb1))
      (O.toSubring.mul_mem (O.toSubring.mul_mem v2 mB) mb1)
    have mb3 : b3∈O := O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem
      (O.toSubring.sub_mem (O.toSubring.mul_mem mC (O.toSubring.sub_mem mF
        (O.toSubring.mul_mem v2 (O.pow_mem mB 3)))) (O.toSubring.mul_mem (O.toSubring.mul_mem v4 mX)
        (O.toSubring.mul_mem mC (O.toSubring.add_mem mE (O.pow_mem mB 2)))))
      (O.toSubring.mul_mem mxq mb1))
      (O.toSubring.mul_mem (O.toSubring.mul_mem v4 (O.pow_mem mB 2)) mb1))
      (O.toSubring.mul_mem (O.toSubring.mul_mem v2 mB) mb2)
    rw [dd3]
    exact saddW1f (smulW1f ti (O.toSubring.sub_mem mi3 (O.toSubring.mul_mem mC (as_member real3))))
      (smulW1f ti3 (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.neg_mem mC) mb3)
        (O.toSubring.mul_mem (O.pow_mem ma 2) (O.toSubring.sub_mem
          (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.neg_mem v8) (O.pow_mem mX 3))
            (O.toSubring.mul_mem (O.toSubring.mul_mem v12 mX) mE)) (O.toSubring.mul_mem v2 mF)))))
  have low := tinyDeepW0m ma mC mB mX mE mF mG (as_member ti) dz dM dJ dN
  have lr := tinyRightW0m ma mC mB mX mE mF mG (as_member ti) dz dM dJ dN
  have ll := tinyLeftW0m ma ml mC mB mX mE mF mG (as_member ti) dz dM dJ dN
  refine ⟨i1,i2,i3,_,di1,di2,di3,saddW1f (saddW1f low (tiny (as_member tt) ll))
      (tiny (as_member ti3) lr),?_⟩
  rw [z0,z1,z2,z3,expandDeepW0m _ _ _ _ _ _ _ _ _ _ _ _ hc,
    expandLeftW0m _ _ _ _ _ _ _ _ _ _ _ _ _ hc,expandRightW0m _ _ _ _ _ _ _ _ _ _ _ _ hc]
  linear_combination I*lin

end QSR.Integration.Ord.AxisField.Lower
