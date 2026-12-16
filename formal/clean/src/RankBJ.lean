import AdjBJ
import ComputeGBJ
import ComputeBBJ
import ComputeCBJ
import ComputeFBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {F : Type} [_root_.Field F] [CharZero F] {v : ℕ → F}

theorem rank (sq : v 0^2= -1) (ni : v 0≠0) (nw : v 1≠0) (na : v 2≠0) (nt : v 14≠0) (nV : v 9≠0)
    (g : (row bodyG kickG).eval v=0) (b : (row bodyB kickB).eval v=0)
    (c : (row bodyC kickC).eval v=0) (f : (row bodyF kickF).eval v=0) :
    v 10=0 ∧ v 11=0 ∧ v 12=0 ∧ v 18=0 := by
  have ng := (evalEq sq finalG).symm.trans g
  have nb := (evalEq sq finalB).symm.trans b
  have nc := (evalEq sq finalC).symm.trans c
  have nf := (evalEq sq finalF).symm.trans f
  have nd : detBJ.eval v≠0 := by
    simp only [detBJ,mul_evalBB,atom_evalBB,powHW1j_evalBB,lit_evalBB,Int.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero ni nw))
      (mul_ne_zero (pow_ne_zero _ na) (mul_ne_zero (pow_ne_zero _ nV) (pow_ne_zero _ nt)))
  refine ⟨?_,?_,?_,?_⟩
  · have p := evalEq sq cert0
    simp only [lhs0,add_evalBB,mul_evalBB,atom_evalBB,ng,nb,nc,nf,mul_zero,add_zero] at p
    exact (mul_eq_zero.mp p.symm).resolve_left nd
  · have p := evalEq sq cert1
    simp only [lhs1,add_evalBB,mul_evalBB,atom_evalBB,ng,nb,nc,nf,mul_zero,add_zero] at p
    exact (mul_eq_zero.mp p.symm).resolve_left nd
  · have p := evalEq sq cert2
    simp only [lhs2,add_evalBB,mul_evalBB,atom_evalBB,ng,nb,nc,nf,mul_zero,add_zero] at p
    exact (mul_eq_zero.mp p.symm).resolve_left nd
  · have p := evalEq sq cert3
    simp only [lhs3,add_evalBB,mul_evalBB,atom_evalBB,ng,nb,nc,nf,mul_zero,add_zero] at p
    exact (mul_eq_zero.mp p.symm).resolve_left nd
end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
