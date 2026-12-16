import Physical78
import Jets77
import Face78
import Elim78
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

def Swift78 (O : ValuationSubring K) (co : ConstantsIn O) (η : K) (v : ResidueField O) : Prop :=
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
    (b = 0 → d=0 ∧ f=0 ∧ z=0 ∧ t=0)

theorem swift78 (rows : FieldRows h r) {w v : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (bound : (k h)^2/X h ∈ O)
    (fast : Vertical71 h O η) : Swift78 h O co η v := by
  letI : CharZero (ResidueField O) := co.characteristic
  let ε := (X h)⁻¹
  have ne : ε ≠ 0 := inv_ne_zero nx
  have hx : ε*X h = 1 := inv_mul_cancel₀ nx
  have bd : ε/(k h)⁻¹^2 ∈ O := by
    rw [inv_pow,div_inv_eq_mul,mul_comm,← div_eq_mul_inv]
    exact bound
  have su : Reduces O (η/ε) 0 := by rw [div_inv_eq_mul];exact fast.1
  obtain ⟨b,hb⟩ := (show ∃ b, Reduces O (ε/(k h)⁻¹^2) b from
    ⟨_,Reduces.self (⟨_,bd⟩ : O)⟩)
  have hy : Reduces O (η*δ (U h)) 1 := by rw [fast.2.2.1];exact Reduces.one O
  obtain ⟨q,t,hs,ds,hp,hq,ht⟩ := jets77 h co st g hw hu hy
  rw [mul_one] at ds hp
  obtain ⟨d,f,z,hd,hf,hz⟩ := kjets78 h g hx
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨e1,e2,e3,e4⟩ := face78 nk ha hb hs hp hq ht hx hd hf hz
    (physical78 h r rows co st g hw hu ne hx su bd)
  exact ⟨b,d,f,z,q,t,su,hb,hd,hf,hz,hs,ds,hp,hq,ht,e1,e2,e3,e4,
    gram78 e1 e2 e3 e4,elim78 na e1 e2 e3 e4⟩

end QSR.Integration.Ord.AxisField.Lower
