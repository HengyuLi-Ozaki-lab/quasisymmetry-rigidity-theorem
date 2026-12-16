import PhysicalTA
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





variable {η γ : K} {R y z : ResidueField O}

theorem orderTorque (g : ClockW0j h O η R) (bd : OrderW0k h O)
    (ng : γ≠0) (mg : γ∈O) (mk : γ*k h∈O) (mx : γ*X h∈O) :
    γ*torque h∈O := by
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  have na : A≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*((k h)⁻¹)^2 := by
    dsimp [V76,S74,q68,A,τ]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have ms : V76 h+2*A*τ∈O := by
    rw [s]
    exact O.toSubring.sub_mem (O.toSubring.mul_mem (g.co _) (g.co _))
      (O.toSubring.mul_mem (O.pow_mem (g.co _) 2) (O.pow_mem (as_member g.st) 2))
  have ma : (2*A)⁻¹∈O := by simpa only [map_inv₀,map_mul,map_ofNat] using g.co ((2*(m.a:ℂ))⁻¹)
  convert O.toSubring.mul_mem ma (O.toSubring.sub_mem (O.toSubring.mul_mem mg ms)
    (bd γ ng mk mx)) using 1
  change γ*τ=_
  field_simp
  <;> ring

theorem logStep (g : ClockW0j h O η R) (ng : γ≠0)
    (dg : Reduces O (η*δ γ/γ) (-y)) :
    Reduces O (η*δ (γ*η)/(γ*η)) (-(y+R)) := by
  rw [neg_add]
  convert dg.add g.de using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have ne := g.ne
  field_simp
  ring

theorem bundle (g : ClockW0j h O η R) {L : K}
    (mg : γ∈intrinsic h) (ng : γ≠0) (mL : L∈intrinsic h)
    (dg : Reduces O (η*δ γ/γ) (-y)) (vz : Reduces O (γ*L) z) :
    Reduces O (γ*η^1*δ L) (y*z) ∧
    Reduces O (γ*η^2*δ (δ L)) ((y+R)*y*z) ∧
    Reduces O (γ*η^3*δ (δ (δ L))) ((y+2*R)*(y+R)*y*z) := by
  have j1 := jetW1i h g.still mg ng mL dg vz
  obtain ⟨j2,j3⟩ := jet2W1i h g.still g.me g.ne (mul_mem mg g.me)
    (mul_ne_zero ng g.ne) (intrinsic_stable h _ mL) g.de (logStep g ng dg) j1
  refine ⟨by rw [pow_one];exact j1,?_,?_⟩
  · convert j2 using 1 <;> ring
  · convert j3 using 1 <;> ring

theorem dx (g : ClockW0j h O η R) :
    Reduces O (η*X h) 1 ∧
    Reduces O (η^2*δ (X h)) R ∧
    Reduces O (η^3*δ (δ (X h))) (2*R^2) ∧
    Reduces O (η^4*δ (δ (δ (X h)))) (6*R^3) := by
  have j : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  have k : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  obtain ⟨a,b,c⟩ := bundle g g.me g.ne (l (first_coords h).2.2.2) k j
  refine ⟨j,?_,?_,?_⟩
  · convert a using 1 <;> ring
  · convert b using 1 <;> ring
  · convert c using 1 <;> ring

theorem logK (g : ClockW0j h O η R) :
    Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
  have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
    rw [Derivation.leibniz_inv,smul_eq_mul,X]
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    field_simp
    ring
  rw [q,g.one]
  exact (Reduces.one O).neg

theorem ratioLog (g : ClockW0j h O η R) :
    Reduces O (η*δ (η*k h)/(η*k h)) (1-R) := by
  have nx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  convert nx.add g.de using 1
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,X]
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    have ne := g.ne
    field_simp
    ring
  ring

theorem unitSlope (g : ClockW0j h O η R) (rz : Reduces O (η*k h) z) (nz : z≠0) :
    R=1 := by
  have e := (ratioLog g).mul rz
  rw [div_mul_cancel₀ _ (rz.nonzero nz)] at e
  have z0 := g.still _ (mul_mem g.me (intrinsic_jets h 0).1) (as_member rz)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (e.unique z0)).resolve_right nz)).symm

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
