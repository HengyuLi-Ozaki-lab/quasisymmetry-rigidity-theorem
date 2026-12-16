import ActualAR
import ArgAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RealAY
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV ChainAW

variable {z T W R L x y E P₀ a r ζ : K}

theorem ratio (ne : η≠0) (nz : z≠0)
    (sz : η*δ z=z*(2-z)+η*a)
    (dζ : η*δ ζ=(2-z)*ζ-mu z T W L-η*r)
    (eζ : ζ=4*z^2*R) :
    (η*δ R-((z-2)*R-mu z T W L/(4*z^2)))/η = moveR z R a r := by
  have nf : 4*z^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  rw [eζ] at dζ
  simp only [sq,Derivation.leibniz,smul_eq_mul,Fast.derivative_numeral δ 4] at dζ
  rw [div_eq_iff ne]
  apply mul_left_cancel₀ nf
  unfold moveR
  linear_combination dζ - 8*z*R*sz +
    mul_div_cancel₀ (mu z T W L) nf + η*(mul_div_cancel₀ r nf) -
    4*z*η*(mul_div_cancel₀ (-2*R*a) nz)

theorem zero {x : K} {y : ResidueField O}
    (r : Reduces O x y) (d : δ x=0) : arg O η x y 0 0 := by
  refine ⟨r,?_⟩
  unfold Change
  rw [d,mul_zero,sub_zero,zero_div]
  exact Reduces.zero O

theorem timeL {l X : ResidueField O} (ne : η≠0)
    (rt : Reduces O T t) (rl : Reduces O L l) (rx : Reduces O x X)
    (dt : η*δ T=(2-P₀)*T) (dl : η*δ L=2*(P₀-2)*L) (ex : P₀= -2+η*x) :
    arg O η T t (4*T) (-X*t) ∧ arg O η L l (-8*L) (2*X*l) := by
  refine ⟨⟨rt,?_⟩,⟨rl,?_⟩⟩
  · unfold Change
    rw [dt,ex,show ((2-(-2+η*x))*T-4*T)/η= -x*T by
      rw [div_eq_iff ne];ring]
    exact rx.neg.mul rt
  · unfold Change
    rw [dl,ex,show (2*((-2+η*x)-2)*L- -8*L)/η=2*x*L by
      rw [div_eq_iff ne];ring]
    exact ((show Reduces O 2 2 by simpa using CubicI.num O 2).mul rx).mul rl

theorem moveR_read {x a r : ResidueField O} {X A R : K}
    (hn : n≠0) (rz : Reduces O z n) (rx : Reduces O X x)
    (ra : Reduces O A a) (rr : Reduces O R r) (co : ConstantsIn O) :
    Reduces O (moveR z X A R) (moveR n x a r) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using CubicI.num O 2
  have four : Reduces O 4 4 := by simpa using CubicI.num O 4
  exact ((((two.neg.mul rx).mul ra).div rz hn).sub
    (rr.div (four.mul (rz.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))))

end QSR.Integration.Ord.AxisField.Lower.RealAY
