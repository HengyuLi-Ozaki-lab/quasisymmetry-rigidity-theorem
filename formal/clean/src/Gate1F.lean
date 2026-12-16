import Param1F
import Perturb1F
import TermH1F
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

variable {r : Remaining} {T : ℂ}

structure Cold (h : Ready u m) (O : ValuationSubring K) (r : Remaining) : Prop extends Early h O r where
  spin1 : Small h O r (.atom 53)
  spin2 : Small h O r (.atom 54)
  spin3 : Small h O r (.atom 55)
  spin4 : Small h O r (.atom 56)
  p : Small h O r pBal
  q : Small h O r pAdj

structure Hot (h : Ready u m) (O : ValuationSubring K) (r : Remaining) : Prop extends Cold h O r where
  xpzero : Small h O r xp0
  xpone : Small h O r xp1
  xptwo : Small h O r xp2
  xpthree : Small h O r xp3

theorem bal_eq (s : Profile m r T) :
    polypBal (m.a:ℂ) m.b m.lam (r.m₂ 0) (r.m₂ 2) T=0 := by
  have e := s.balance
  unfold cst moment at e
  unfold polypBal
  linear_combination e

theorem offset_eq (s : Profile m r T) :
    polypAdj (m.a:ℂ) m.b m.lam (r.m₂ 0) (r.m₂ 2) r.n₂ T=0 := by
  have e := s.adj0
  have z := div_mul_cancel₀ (2*cst m^2*force m r*m.lam+2*cst m^2*(m.lam:ℂ)^2+cst m^2*r.n₂-
      4*cst m*force m r*moment m r-5*cst m*moment m r*m.lam-
      2*cst m*m.a*m.lam+6*moment m r*m.a)
    (mul_ne_zero (show (2:ℂ)≠0 by norm_num) (nc m))
  change offset m r * (2*cst m) = _ at z
  rw [s.force0] at z
  unfold cst moment at z e
  unfold polypAdj
  linear_combination 2*(m.a:ℂ)*m.b*e-z

theorem cool (r : Remaining) (co : ConstantsIn O) (s : Profile m r T)
    (b : TangentT1 h O) (v : Early h O r) (rt : Reduces O (torque h) (putConstant co T))
    (rf : Reduces O (δ (torque h)) 0) : Cold h O r := by
  have i := intrinsic_stable h _ (torsion_mem h)
  have x := congrArg (putConstant co) (bal_eq s)
  have y := congrArg (putConstant co) (offset_eq s)
  simp only [polypBal,polypAdj,map_add,map_mul,map_sub,map_neg,map_pow,map_zero,map_ofNat] at x y
  refine ⟨v,rf,(b.2.2.2 _ i 1).2 rf,(b.2.2.2 _ i 2).2 rf,(b.2.2.2 _ i 3).2 rf,?_,?_⟩
  · have z := liftpBal r co rt
    unfold polypBal at z
    rw [x] at z
    exact z
  · have z := liftpAdj r co rt
    unfold polypAdj at z
    rw [y] at z
    exact z

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
