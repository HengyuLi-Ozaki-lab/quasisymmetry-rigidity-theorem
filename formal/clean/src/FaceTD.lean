import H2TD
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
namespace CommonTD
open FaceZ





open Bound0y
def Front {F : Type} [Field F] (R Z T X : F) : Prop :=
  (R=1 ∧ Z≠0 ∧
    ((T=0 ∧ X= -12-160*Z^2) ∨
     (T≠0 ∧ 16*T^2=29-64*Z^2 ∧ 2*X= -169))) ∨
  (PosIW1i (1-R) ∧ Z=0 ∧
    ((T=0 ∧ R*(X+4)+8=0) ∨
     (T≠0 ∧ (6*R^2+10*R)*T^2=6*R^2+14*R+9 ∧
       R^2*(5+3*R)*X= -4*(36+75*R+49*R^2+9*R^3))))

theorem label (m : Mark Ω B Ψ) (r : Remaining) :
    CommonTA.labelTA m r=(tag m r:ℂ) := by
  unfold CommonTA.labelTA CommonTA.xiF tag
  push_cast
  rfl

theorem front (r : Remaining) {R Z T : ResidueField O}
    (g : ClockW0j h O (X h)⁻¹ R)
    (rz : Reduces O (X h/k h) Z) (rt : Reduces O ((k h)⁻¹*torque h) T)
    (cl : CommonTA.Classification h O (X h)⁻¹ R (putConstant g.co (CommonTA.labelTA m r))) :
    Front R Z T (putConstant g.co (tag m r:ℂ)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  rw [label] at cl
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nx := right_ne_zero_of_mul_eq_one g.one
  have eq : (X h)⁻¹*k h*(X h/k h)=1 := by field_simp
  rcases cl with ⟨sk,_⟩|⟨rfl,z,u,nz,kz,tu,c⟩|⟨s,pr,v,rv,c⟩
  · have w := sk.mul rz
    rw [eq,zero_mul] at w
    exact (one_ne_zero ((Reduces.one O).unique w)).elim
  · have z1 := kz.mul rz
    rw [eq] at z1
    have j := z1.unique (Reduces.one O)
    have y := tu.mul rz
    rw [show (X h)⁻¹*torque h*(X h/k h)=(k h)⁻¹*torque h by
      field_simp] at y
    have a := rt.unique y
    have n := right_ne_zero_of_mul_eq_one j
    refine .inl ⟨rfl,n,?_⟩
    rcases c with ⟨rfl,x⟩|⟨u0,e,x⟩
    · rw [zero_mul] at a
      refine .inl ⟨a,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      rw [show z^2*(-12-160*Z^2)= -12*z^2-160*(z*Z)^2 by ring,j]
      linear_combination x
    refine .inr ⟨a.symm ▸ mul_ne_zero u0 n,?_,x⟩
    rw [a,show 16*(u*Z)^2=(16*u^2)*Z^2 by ring,e,
      show (29*z^2-64)*Z^2=29*(z*Z)^2-64*Z^2 by ring,j]
    ring
  rw [div_eq_inv_mul] at rz
  rw [rt.unique rv]
  exact .inr ⟨pr,rz.unique s,c⟩

end CommonTD
end QSR.Integration.Ord.AxisField.Lower
