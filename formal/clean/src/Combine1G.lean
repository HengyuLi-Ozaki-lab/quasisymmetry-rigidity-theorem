import Row1G
import Labels1G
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

theorem initial (co : ConstantsIn O) {a c l d n w t f y : K}
    {C L D N W T A H I b g i j r s : ResidueField O}
    (tang : TangentT1 h O) (ck : c≠0) (rx : Reduces O (X h) W)
    (pc : Lift h O 1 c 0 C 0) (pl : Lift h O 1 l 0 L 0)
    (pd : Lift h O 1 d 0 D 0) (pn : Lift h O 1 n 0 N 0)
    (pw : Lift h O 1 w (-(w^2+c)) W A) (pt : Lift h O 1 t f T 0)
    (pf : Lift h O 1 f (w*f) 0 (H+I*W^2))
    (py : Lift h O 1 y (-w*y-a*(l-2*t)-rad a c l d 0 w t f) (-T^2*W)
       (2*(-T^2*W)^2+b^2-(r+s*W^2)))
    (cc : Pair74 h O 1 1 C 0) (pg : Pair74 h O 1 1 g 0)
    (pi : Pair74 h O 1 1 i 0) (pj : Pair74 h O 1 1 j 0)
    (ww : Pair74 h O 1 1 W (-(W^2+C)))
    (read : Reduces O (k h^2*(c*w*y-pJ c l d 0 n w t f)) (C*(g+i*W^2+j*(W^2)^2))) :
    let F := linF C L D T
    Reduces O (k h^2*constraint a c l d n w t f)
      (cubic (eConst C g) (eOne C b T A i r H F) (eTwo C T i j s I F) (eThree C j) (W^2)) := by
  have first := jetG co pc pl pd pn pw pt pf py
  have next := first.unit tang read (pairG cc pg pi pj ww) rx
  have prod := (((num O 2).mul (pw.ref.pow 2)).add pc.ref).mul read
  simp only [Nat.cast_ofNat] at prod
  convert (pw.ref.neg.mul next).sub prod using 1
  · rw [pullback a c l d n w t f y ck]
    ring
  · exact (combine C b L D T W A g i j r s H I).symm

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
