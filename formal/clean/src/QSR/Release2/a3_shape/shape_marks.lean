import QSR.Release2.a3_shape.shape_coframe

/-! A nonconstant first divided transverse coefficient on the actual compact
surface supplies arbitrarily small bilateral Cramer multipliers. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.TokamakMeridionalObstruction
open QSR.GradedFront Set Filter Matrix
open scoped Topology ContDiff
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer

open private norm_total from QSR.Release2.a3_turn.turn_isodynamic
theorem amplitude_marks {Ω : Set V} {B u : Field} {p ψ f : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (η : ℝ→ℝ) (dη : Differentiable ℝ η)
    (hv : constant Ω ψ (strength B) y) (h1 : constant Ω ψ (normalJet ψ (strength B) 1) y)
    (sf : ∀ x∈level Ω ψ y,∀ᶠ v in 𝓝 x,ContDiffAt ℝ ∞ f v)
    (qeq : ∀ x∈level Ω ψ y,labelQ B p =ᶠ[𝓝 x] fun z => η (ψ z)*value B f z)
    (uf : ∀ x∈level Ω ψ y, act u f x=0)
    (different : ∃ x∈level Ω ψ y,∃ w∈level Ω ψ y,f x≠f w) :
    ∀ ε>0,∃ x∈level Ω ψ y,∃ L M : ℝ,|M|<ε ∧ CoefficientGerm B p ψ L M x := by
  let S := level Ω ψ y
  obtain ⟨_,ins,rs⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  obtain ⟨γ,a,b,c,ac,cb,path,ode,both,_,_,_,za,zb,_⟩ :=
    regular_level_minmax_turn dom eq qs iy ry (fun x hx => (sf x hx).self_of_nhds.differentiableAt (by simp)) uf different
  have neq : f (γ a)≠f (γ b) := both.elim (fun h => h.1.ne) (fun h => h.1.ne')
  let h := Real.sqrt (strength B y)
  have hp : 0<h := Real.sqrt_pos.mpr (positive_strength eq iy)
  let v := value B f
  let E := act (eField B) v
  let Q := act (fluxNormal ψ) (labelQ B p)
  let G := act (fluxNormal ψ) (totalPressure p B)
  have Sv (x : V) (hx : x∈S) : ContDiffAt ℝ ∞ v x :=
    act_smooth (frame_smooth eq qs (ins hx) (rs x hx)).1 (sf x hx).self_of_nhds
  have norm (w : Scalar) (t : ℝ) : act B w (γ t)=h*act (eField B) w (γ t) := by
    simp only [act,eField,map_smul,smul_eq_mul,hv _ (path t)]
    change _=h*(h⁻¹*_)
    rw [←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have d (w : Scalar) (t : ℝ) (reg : DifferentiableAt ℝ w (γ t)) :
      HasDerivAt (fun r => w (γ r)) (h*act (eField B) w (γ t)) t := by
    rw [←norm]
    exact reg.hasFDerivAt.comp_hasDerivAt t (ode t)
  have ce : Continuous (fun t => E (γ t)) := continuous_iff_continuousAt.mpr fun t =>
    (act_smooth (frame_smooth eq qs (ins (path t)) (rs _ (path t))).1 (Sv _ (path t))).continuousAt.comp (ode t).continuousAt
  have cq : Continuous (fun t => Q (γ t)) := continuous_iff_continuousAt.mpr fun t => by
    have fr := frame_smooth eq qs (ins (path t)) (rs _ (path t))
    exact (act_smooth fr.2 (act_smooth fr.1 (total_smooth eq (ins (path t))))).continuousAt.comp (ode t).continuousAt
  let μ := act (fluxNormal ψ) (totalPressure p B) y
  obtain ⟨P,pr⟩ := qs.flux.pressureProfile
  have normal (x : V) (hx : x∈S) : G x=μ := by
    dsimp [G,μ]
    rw [norm_total dom eq qs (ins hx) (rs x hx) pr,norm_total dom eq qs iy ry pr,hx.2]
    exact congrArg (_ + ·) (h1 x hx)
  have nzμ := normal_total_nonzero dom eq qs iy ry hv h1 y ⟨subset_closure iy,rfl⟩
  have shape : (∃ k : ℝ,k≠0 ∧ ∀ t,G (γ t)=k) ∨ (∃ d : ℝ,∀ t,G (γ t)=d+f (γ t)) :=
    Or.inl ⟨μ,nzμ,fun t => normal _ (path t)⟩
  intro ε ep
  obtain ⟨t,_,nz,small⟩ := two_stationary_ends (fun t => d f t ((sf _ (path t)).self_of_nhds.differentiableAt (by simp)))
    (fun t => d v t ((Sv _ (path t)).differentiableAt (by simp))) za zb neq ce cq shape ep
  have ok := amplitude_coefficient_germ dom eq qs (ins (path t)) (rs _ (path t)) η dη (sf _ (path t)) (qeq _ (path t)) nz
  refine ⟨γ t,path t,_,_,?_,ok⟩
  rw [neg_div,abs_neg]
  exact small

#print axioms amplitude_marks
end QSR.FrontCramer.Turn
