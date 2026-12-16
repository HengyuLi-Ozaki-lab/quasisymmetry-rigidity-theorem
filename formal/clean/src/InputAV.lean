import FinalWeightAV
import ConstantsAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem incoming {t w ξ L : ResidueField O} (co : ConstantsIn O)
    (et : Eigen h O η 1 t) (ew : Eigen h O η 0 w) (eL : Eigen h O η (-2) L)
    (eq : 4*2^2*ξ=2*t-8*w-32*L) :
    Top h O η 1 ξ (t/8) (-w/2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  norm_num at eq
  have z := ((((Eigen.lit h O η 2).mul et).top.sub
    (((Eigen.lit h O η 8).mul ew).top.up)).sub
    (((Eigen.lit h O η 32).mul eL).top.raise 1 (by decide))).div (Eigen.lit h O η 16)
  rw [← eq,mul_div_cancel_left₀ _ (by norm_num : (16:ResidueField O)≠0)] at z
  exact z.change (by ring) (by ring)

theorem slopeInputs {a b s lam r6 r7 r8 w : ResidueField O}
    (ea : Eigen h O η 0 a) (eb : Eigen h O η 0 b) (es : Eigen h O η 0 s)
    (el : Eigen h O η 0 lam) (ep : Eigen h O η 0 r6)
    (eq : Eigen h O η 0 r7) (er : Eigen h O η 0 r8) (ew : Eigen h O η 0 w) :
    Eigen h O η 0 (2*(b*lam-4*r6+2*b*r8/a)*w-6*b*r7) ∧
    Eigen h O η 0 (6*s*r7/a-2*lam^2) := by
  have two := Eigen.lit h O η 2
  have four := Eigen.lit h O η 4
  have six := Eigen.lit h O η 6
  exact ⟨((two.mul (((eb.mul el).sub (four.mul ep)).add
    (((two.mul eb).mul er).div ea))).mul ew).sub ((six.mul eb).mul eq),
    (((six.mul es).mul eq).div ea).sub (two.mul (el.pow 2))⟩

end QSR.Integration.Ord.AxisField.Lower.EulerAV
