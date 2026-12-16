import Share0v
import Basic0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace Equal0v
open FaceZ




open Time0u


structure Stationary (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (w x t : ResidueField O) : Prop where
  base : Base h O co w
  rx : Reduces O (X h) x
  rt : Reduces O (torque h/k h) t
  even : let i := putConstant co
         i (m.b:ℂ)*(i (m.a:ℂ)*i (r.p₂ 0:ℂ)-i (m.b:ℂ)*i (r.p₂ 2:ℂ)-i (r.p₂ 1:ℂ)*w)+
           2*w*x+2*t^2*w*(4*x-w)=0
  odd : t*(x-w)*(2*t^2*w+9*x-4*w)=0
  extra : higher0v m r co w x 0 t (t*x) (t*x^2)=0

theorem stationary (r : Remaining) (rows : FieldRows h r)
    {co : ConstantsIn O} {w x t : ResidueField O} (u : Base h O co w)
    (rx : Reduces O (X h) x) (rt : Reduces O (torque h/k h) t) :
    Stationary h r O co w x t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a : putConstant co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨η,e,_,small⟩ := pole_inverse u.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨η,eq_inv_of_mul_eq_one_left e,small⟩
  obtain ⟨_,_,_,_,rd,_⟩ := u.values
  have rf := derivative u rx (torsion_mem h) rt
  have rj := derivative u rx (intrinsic_stable h _ (torsion_mem h)) rf
  rw [mul_assoc,←pow_two] at rj
  obtain ⟨er,eh,ej⟩ := shared0v r rows u.tng co sk u.shear rx rd rt rf rj
  have sq := u.sq
  rw [FaceZ.constant,map_mul] at sq
  exact ⟨u,rx,rt,staticRadial a sq er,staticOdd sq eh,ej⟩

theorem byLimits (r : Remaining) (rows : FieldRows h r)
    (q : Time0u.Limits h r) (co : ConstantsIn O)
    (out : k h∉O) (mx : X h∈O) : ∃ w x t, Stationary h r O co w x t := by
  obtain ⟨mt,w,d,_⟩ := q O co out mx
  exact ⟨_,_,_,stationary r rows d (Reduces.self (⟨_,mx⟩:O)) (Reduces.self (⟨_,mt⟩:O))⟩

end Equal0v
end QSR.Integration.Ord.AxisField.Lower
