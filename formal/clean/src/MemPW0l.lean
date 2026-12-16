import ShiftPW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

theorem memrestP1W0l {O : ValuationSubring K} {a c l p5 p6 p7 p8 t C e B X Z M : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp5 : p5∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mt : t∈O) (mC : C∈O) (me : e∈O) (mB : B∈O) (mX : X∈O) (mZ : Z∈O) (mM : M∈O) :
    restP1W0l a c l p5 p6 p7 p8 t C e B X Z M ∈ O := by
  have n2 : (2:K)∈O := natCast_mem O.toSubring 2
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n8 : (8:K)∈O := natCast_mem O.toSubring 8
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n20 : (20:K)∈O := natCast_mem O.toSubring 20
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n6) (O.pow_mem mB 2)) mC) ma) mp7) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 (O.pow_mem mB 2)) (O.pow_mem ma 2)) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) mC) mX) ma) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mB) mC) mZ) (O.pow_mem ma 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mB) mC) mZ) ma) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem mB mC) (O.pow_mem ma 2)) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mB) mC) (O.pow_mem ma 2)) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mB) mC) (O.pow_mem ma 2)) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mB) mC) ma) mc) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mB) mC) mc) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mB) mX) (O.pow_mem ma 2)) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) mZ) ma) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mB) (O.pow_mem ma 3)) me) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mC) mM) (O.pow_mem ma 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mC) mM) mc)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n20 mC) mX) mZ) (O.pow_mem ma 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mC) mX) mZ) ma) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mC) mX) mZ) mc)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem mC mX) (O.pow_mem ma 2)) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mC) mX) (O.pow_mem ma 2)) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mC) mX) (O.pow_mem ma 2)) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mC) mX) ma) mc) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mC) mX) mc) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mX) (O.pow_mem ma 3)) me) mp7) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 (O.pow_mem mZ 2)) (O.pow_mem ma 2)) (O.pow_mem mt 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 (O.pow_mem mZ 2)) ma) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.pow_mem mZ 2) mc)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mZ) (O.pow_mem ma 4)) me) (O.pow_mem mt 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mZ) (O.pow_mem ma 2)) mc) me) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem mZ (O.pow_mem ma 2)) me) (O.pow_mem ml 2)) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mZ) (O.pow_mem ma 2)) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mZ) (O.pow_mem ma 2)) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mZ) ma) mc) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mZ) mc) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 (O.pow_mem ma 4)) (O.pow_mem me 2)) mp6) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem ma 3) mc) (O.pow_mem me 2)) ml) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 (O.pow_mem ma 3)) (O.pow_mem me 2)) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 (O.pow_mem ma 3)) (O.pow_mem me 2)) mp5)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem ma 2) mc) (O.pow_mem me 2)) (O.pow_mem ml 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 (O.pow_mem ma 2)) mc) (O.pow_mem me 2)) mp8) (O.pow_mem mt 2)))

theorem memrestP2W0l {O : ValuationSubring K} {a c l p6 p7 p8 t C e B X E Z M j0 j1 D : K}
    (ma : a∈O) (mc : c∈O) (ml : l∈O) (mp6 : p6∈O) (mp7 : p7∈O) (mp8 : p8∈O) (mt : t∈O) (mC : C∈O) (me : e∈O) (mB : B∈O) (mX : X∈O) (mE : E∈O) (mZ : Z∈O) (mM : M∈O) (mj0 : j0∈O) (mj1 : j1∈O) (mD : D∈O) :
    restP2W0l a c l p6 p7 p8 t C e B X E Z M j0 j1 D ∈ O := by
  have n2 : (2:K)∈O := natCast_mem O.toSubring 2
  have n3 : (3:K)∈O := natCast_mem O.toSubring 3
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  have n6 : (6:K)∈O := natCast_mem O.toSubring 6
  have n11 : (11:K)∈O := natCast_mem O.toSubring 11
  have n12 : (12:K)∈O := natCast_mem O.toSubring 12
  have n20 : (20:K)∈O := natCast_mem O.toSubring 20
  have n25 : (25:K)∈O := natCast_mem O.toSubring 25
  have n36 : (36:K)∈O := natCast_mem O.toSubring 36
  have n88 : (88:K)∈O := natCast_mem O.toSubring 88
  have n120 : (120:K)∈O := natCast_mem O.toSubring 120
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n20) (O.pow_mem mB 2)) (O.pow_mem ma 2)) mj0) (O.pow_mem mt 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n11 mB) mC) mZ) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n6 mB) mD) ma) mc) mp7)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n120 mB) mX) (O.pow_mem ma 2)) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mB) (O.pow_mem ma 2)) mj1) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mC) mM) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n25 mC) mX) mZ) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mD) (O.pow_mem ma 2)) mc) me) mp6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mD) (O.pow_mem ma 2)) mc) me)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem mD ma) (O.pow_mem mc 2)) me) ml)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n4 mD) (O.pow_mem mc 2)) me) mp8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n12 mE) (O.pow_mem ma 2)) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n88 (O.pow_mem mX 2)) (O.pow_mem ma 2)) mj0) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n36 mX) (O.pow_mem ma 2)) mj1) (O.pow_mem mt 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n3 (O.pow_mem mZ 2)) mj0) (O.pow_mem mt 2)))

theorem memrestP3W0l {O : ValuationSubring K} {B X j0 : K}
    (mB : B∈O) (mX : X∈O) (mj0 : j0∈O) :
    restP3W0l B X j0 ∈ O := by
  have n2 : (2:K)∈O := natCast_mem O.toSubring 2
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.neg_mem n2) (O.pow_mem mB 2)) mj0) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n2 mB) mX) mj0))

theorem memrestP4W0l {O : ValuationSubring K} {B X j0 j1 : K}
    (mB : B∈O) (mX : X∈O) (mj0 : j0∈O) (mj1 : j1∈O) :
    restP4W0l B X j0 j1 ∈ O := by
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  have n8 : (8:K)∈O := natCast_mem O.toSubring 8
  have n10 : (10:K)∈O := natCast_mem O.toSubring 10
  exact (O.toSubring.add_mem (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem n10 mB) mj0) (O.toSubring.mul_mem (O.toSubring.mul_mem n8 mX) mj0)) (O.toSubring.mul_mem n4 mj1))

theorem memrestP5W0l {O : ValuationSubring K} {j0 : K}
    (mj0 : j0∈O) :
    restP5W0l j0 ∈ O := by
  have n4 : (4:K)∈O := natCast_mem O.toSubring 4
  exact (O.toSubring.mul_mem n4 mj0)


end QSR.Integration.Ord.AxisField.Lower
