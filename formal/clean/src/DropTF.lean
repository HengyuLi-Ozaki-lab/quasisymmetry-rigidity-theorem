import CheckRTF
import CheckHTF
import LinearRTF
import LinearHTF
import RankTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


open FastGe
variable {p : Frame h O E s ρ d} {i : ℂ} {r : Remaining} {χ ι A B C : ResidueField O}

theorem xiIdentity (p : Frame h O E s ρ d) (r : Remaining) (x : Bound0y.tag m r= -31/2) :
    let φ := putConstant p.co
    2*φ (m.a:ℂ)*φ (m.b:ℂ)*φ (m.lam:ℂ)-8*φ (m.a:ℂ)*φ (r.p₂ 0:ℂ)-
      31*φ (m.a:ℂ)+4*φ (m.b:ℂ)*φ (r.p₂ 2:ℂ)=0 := by
  have z : 2*m.a*m.b*m.lam-8*m.a*r.p₂ 0-31*m.a+4*m.b*r.p₂ 2=0 := by
    unfold Bound0y.tag at x
    have na := m.a_ne
    field_simp at x
    linear_combination -x
  have e := congrArg ((putConstant p.co).comp Complex.ofRealHom) z
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at e
  exact e

theorem rankDrop (r : Remaining) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) (hi : i^2= -1) (ne : tilt h i≠0)
    (nc : χ≠0) (pd : PosIW1i d) (sd : PosIW1i (2-d)) (u : d*B=2*A*χ)
    (ok : ∀ j, Tracks p (symbols p r χ (putConstant p.co i) A B C) (inputs h r i j) (feed j)) :
    A=0 ∧ B=0 ∧ C=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  exact full_rank ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)) nc
    (CommonTB.root _ hi) (xiIdentity p r xi) pd sd u
    (readR r ok (rowR r rows hi ne)) (readH r ok (rowH r rows hi ne))

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
