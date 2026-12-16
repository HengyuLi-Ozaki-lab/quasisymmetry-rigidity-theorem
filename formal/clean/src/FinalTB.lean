import JoinTB
import OrientTB
import ScaleTB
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
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

def WeakResult (h : Ready u m) (O : ValuationSubring K) (η : K)
    (co : ConstantsIn O) (R ξ : ResidueField O) : Prop :=
  (4+2*R-8*R^2)*ξ=40+92*R+37*R^2 ∧
  ∃ (i : ℂ) (Y : ResidueField O),
    i^2= -1 ∧ Reduces O (η*torque h) (-putConstant co i*(R+1)) ∧
    Reduces O (shift h i/(η*k h^2)) Y ∧ Y≠0 ∧
    32*(R+1)*(4*R^2-R-2)*Y=putConstant co i*(5*R^2+16*R+8)

theorem weak (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (sk : Reduces O (η*k h) 0)
    {z : ResidueField O} (rt : Reduces O (η*torque h) z) (sq : z^2= -(R+1)^2) :
    WeakResult h O η g.co R (putConstant g.co (CommonTA.labelTA m r)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨i,hi,rfl⟩ := orient g sq
  have ri := root (putConstant g.co) hi
  by_cases m0 : shift h i/(η*k h^2)∈O
  · obtain ⟨Y,rv⟩ := EqualAD.datum _ m0
    have p := finite g hi rw sk rv
    obtain ⟨f,n,a⟩ := solve g.pos ri (derive r rows p)
    exact ⟨f,i,Y,hi,rt,rv,n,a⟩
  obtain ⟨D,l,v,p⟩ := large g hi rw sk (small g rw rt) m0
  exact (strict g.pos ri l v (derive r rows p)).elim

theorem actual (r : Remaining) (rows : FieldRows h r)
    (g : ClockW0j h O η R) (rw : Reduces O (η*W h) (-R))
    (cases : CommonTA.Classification h O η R (putConstant g.co (CommonTA.labelTA m r)))
    (sk : Reduces O (η*k h) 0) :
    WeakResult h O η g.co R (putConstant g.co (CommonTA.labelTA m r)) := by
  rcases cases with ⟨_,_,z,rt,sq⟩|⟨_,z,_,nz,rz,_⟩|⟨sz,_⟩
  · exact weak r rows g rw sk rt sq
  · exact (nz (rz.unique sk)).elim
  have v := sk.mul sz
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [←mul_assoc,mul_inv_cancel_right₀ nk,g.one,zero_mul] at v
  exact (one_ne_zero ((Reduces.one O).unique v)).elim

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
