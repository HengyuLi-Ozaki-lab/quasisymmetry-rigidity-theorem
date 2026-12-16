import DiffAG
import RestAG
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


theorem extract (co : ConstantsIn O) (g : Tangent69 h O η) {x e d y M A R : K}
    (mx : x∈intrinsic h) (me : e∈intrinsic h)
    (md : d∈intrinsic h) (my : y∈intrinsic h)
    (rx : Reduces O x 0) (re : Reduces O e 0)
    (rd : Reduces O d 0) (ry : Reduces O y 0)
    (dx : η*δ x=2*x+y) (de : η*δ e=(2-(e-d)/4)*e)
    (dd : η*δ d=(2-(e-d)/4)*e-4*M)
    (na : A≠0)
    (p : Tiny134 O A (eqM2g (x-2) ((e-d)/4) e M))
    (q : Tiny134 O A (eqQ2g (x-2) ((e-d)/4) e (y+2*x) (η*δ y+2*(y+2*x))))
    (b : Tiny134 O A (eqB2g (x-2) ((e-d)/4) e (y+2*x)))
    (wx : x^2/R∈O) (we : e^2/R∈O) (wd : d/R∈O)
    (wy : y/R∈O) (wm : x*e/R∈O) (wa : A/R^2∈O) :
    Tiny134 O (R^2) (cone x e d) := by
  have u : Tiny134 O A (full x e d y) := by rw [link];exact b.mul (ofNat_mem O.toSubring 4)
  have a := u.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw [div_self g.ne];exact Reduces.one O)
    (fullI h mx me md my)
  have v := a.mul (show (288:K)∈O from ofNat_mem O.toSubring 288)
  rw [differential,dx,de,dd] at v
  obtain ⟨i,j,k⟩ := intFactors (as_member rx) (as_member re) (as_member rd) (as_member ry)
  have w := (((u.mul i).add v).add (p.mul j)).add (q.mul k)
  rw [←algebra] at w
  have r := (rescale na wa w).sub (restTiny rx re rd ry wx we wd wy wm)
  rw [add_sub_cancel_right] at r
  exact cancelNat co 144 r

end QSR.Integration.Ord.AxisField.Lower.OriginAG
