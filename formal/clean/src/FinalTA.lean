import ClassTA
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
namespace CommonTA
open FaceZ





noncomputable def labelTA (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  xiF (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.p₂ 0:ℂ) (r.p₂ 2:ℂ)

def Classification (h : Ready u m) (O : ValuationSubring K) (η : K)
    (R ξ : ResidueField O) : Prop :=
  (Reduces O (η*k h) 0 ∧ PosIW1i (R-1) ∧
    ∃ u, Reduces O (η*torque h) u ∧ u^2= -(R+1)^2) ∨
  (R=1 ∧ ∃ z u, z≠0 ∧ Reduces O (η*k h) z ∧ Reduces O (η*torque h) u ∧
      ((u=0 ∧ (ξ+12)*z^2= -160) ∨ (u≠0 ∧ 16*u^2=29*z^2-64 ∧ 2*ξ= -169))) ∨
  (Reduces O ((k h)⁻¹*X h) 0 ∧ PosIW1i (1-R) ∧
    ∃ u, Reduces O ((k h)⁻¹*torque h) u ∧
      ((u=0 ∧ R*(ξ+4)+8=0) ∨
       (u≠0 ∧ (6*R^2+10*R)*u^2=6*R^2+14*R+9 ∧
          R^2*(5+3*R)*ξ= -4*(36+75*R+49*R^2+9*R^3))))

variable {η : K} {R : ResidueField O}

theorem classify (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (bd : OrderW0k h O) (rw : Reduces O (η*W h) (-R)) :
    Classification h O η R (putConstant g.co (labelTA m r)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nr := nonzeroIW1i g.pos
  have me : η*k h∈intrinsic h := mul_mem g.me (intrinsic_jets h 0).1
  have ne := mul_ne_zero g.ne nk
  unfold labelTA xiF
  simp only [map_sub,map_mul,map_ofNat,map_div₀]
  by_cases ok : η*k h ∈ O
  · obtain ⟨z,rz⟩ := EqualAD.datum _ ok
    obtain ⟨u,ru,p⟩ := up r rows g bd rw rz
    obtain ⟨a,b⟩ := weakTop na nr p
    by_cases nz : z=0
    · subst z
      have m := g.strict _ me ne rz _ (ratioLog g)
      rw [neg_sub] at m
      exact .inl ⟨rz,m,u,ru,bounded a⟩
    have e := unitSlope g rz nz
    subst R
    exact .inr (.inl ⟨rfl,z,u,nz,rz,ru,middle nz a b⟩)
  obtain ⟨t,q,_,s⟩ := pole_inverse ok
  have z : Reduces O (η*k h)⁻¹ 0 := ⟨t,eq_inv_of_mul_eq_one_left q,s⟩
  have v := g.strict _ (inv_mem me) (inv_ne_zero ne) z _ (logInvW1jS ne (ratioLog g))
  rw [neg_neg] at v
  rw [mul_inv_rev,inv_eq_of_mul_eq_one_right g.one] at z
  obtain ⟨u,ru,p⟩ := down r rows g bd rw z
  obtain ⟨a,b⟩ := strongTop na nr p
  exact .inr (.inr ⟨z,v,u,ru,higher a b⟩)

theorem actual (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) :
    ∃ R : ResidueField O, ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      Classification h O (X h)⁻¹ R (putConstant co (labelTA m r)) := by
  rcases ends O co kout with ⟨_,_,w,rw,_⟩|⟨xo,R,g,sub⟩
  · exact (wout (as_member rw)).elim
  have rw := ((sub.resolve_left fun p => wout p.1).2.1)
  exact ⟨R,g,rw,classify r rows g (boundsW0k h r rows ends O co kout xo).1 rw⟩

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
