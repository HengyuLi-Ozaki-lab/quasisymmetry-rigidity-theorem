import System78
import Speed79
import Normalize79
import Wjets79
import Kjets79
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
 {ε : K}

def Directions79 (O : ValuationSubring K) (co : ConstantsIn O) (η : K) (v : ResidueField O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let ε := (X h)⁻¹
  let s := -2*v
  let p := (-2:ResidueField O)
  ∃ b d f z q t : ResidueField O,
    Reduces O (η/ε) 0 ∧ Reduces O (ε/(k h)⁻¹^2) b ∧
    Reduces O (ε*η*((k h)⁻¹*δ^[2] (k h))) d ∧
    Reduces O (ε*η^2*((k h)⁻¹*δ^[3] (k h))) f ∧
    Reduces O (ε*η^3*((k h)⁻¹*δ^[4] (k h))) z ∧
    Reduces O (S74 h) s ∧ Reduces O (η*δ (S74 h)) p ∧
    Reduces O (η*δ (δ (W h))) p ∧ Reduces O (η^2*δ (δ (δ (W h)))) q ∧
    Reduces O (η^3*δ (δ (δ (δ (W h))))) t ∧
    2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0 ∧
    2*b^2*(s*t+3*p*q)+8*a^2*(z+3*d*f)=0 ∧
    -2*(-t-d*q+f*p+z*s)=0 ∧
    2*b^2*(p*t+q^2)+8*a^2*(d*z+f^2)=0 ∧
    4*(4*a^2*d+b^2*s*p)*(4*a^2*d*f+b^2*p*q)=(2*a*b*(s*f-q))^2 ∧
    (b = 0 → d=0 ∧ f=0 ∧ z=0 ∧ t=0) ∧
    (b ≠ 0 → 4*a^2+b^2*s^2 ≠ 0 →
      s*f=q ∧ z=d*f ∧ t=p*f ∧ (f=0 ∨ 4*a^2*d+b^2*s*p=0) ∧ (f=0 → 4*a^2*d^2+b^2*p^2=0))

theorem directions79 (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) {w v : ResidueField O}
    (hw : Reduces O (W h) w) (mw : δ (W h) ∈ O)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      Transcendental ℂ w) (nx : X h ≠ 0)
    (vertical : Vertical71 h O η) (fast : Swift78 h O co η v) :
    Directions79 h O co η v := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,su,hb,hd,hf,hz,hs,ds,hp,hq,ht,e1,e2,e3,e4,gram,zero⟩ := fast
  refine ⟨b,d,f,z,q,t,su,hb,hd,hf,hz,hs,ds,hp,hq,ht,e1,e2,e3,e4,gram,zero,?_⟩
  intro nb no
  have dl : δ η ∈ O := by
    have t := g.log _ g.inside
    rwa [mul_comm η, mul_div_cancel_right₀ _ g.ne] at t
  obtain ⟨l,hl⟩ := (show ∃ l, Reduces O (δ η) l from ⟨_,Reduces.self (⟨_,dl⟩ : O)⟩)
  obtain ⟨u,du⟩ := krates79 h co g vertical.1 nx nb hb hd hf hl
  obtain ⟨dw,y,dy⟩ := wrates79 h g hw mw hs ds hp hq hl
  obtain ⟨nA,pe,ge⟩ := clear79 nb no e1 gram
  have hv := speed79 h rank co st g tw dw u y du dy pe ge nA
  let a := putConstant co (m.a:ℂ)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have e : (-2*v)*f=q := by
    apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero (by norm_num : (2:ResidueField O) ≠ 0) na) nb)
    change (-2*v)*(2*a/b*f)-2*a/b*q=0 at hv
    linear_combination hv
  exact ⟨e,classify79 no e1 e2 e3 gram e⟩

end QSR.Integration.Ord.AxisField.Lower
