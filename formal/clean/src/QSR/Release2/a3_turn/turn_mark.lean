import QSR.Release2.a3_turn.turn_intrinsic_center
import QSR.Release2.a3_turn.turn_extremes
import QSR.Release2.a3_turn.turn_two_ends

/-! A nonconstant first divided transverse coefficient on the actual compact
surface supplies arbitrarily small bilateral Cramer multipliers. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.TokamakMeridionalObstruction
open Set Filter Matrix
open scoped Topology ContDiff
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer

theorem marks_of_division {Ω : Set V} {B u : Field} {p ψ f : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (n : ℕ) (H : ℝ→ℝ)
    (sf : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ v in 𝓝 x,ContDiffAt ℝ ∞ f v)
    (sh : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ v in 𝓝 x,DifferentiableAt ℝ H (offset ψ (ψ y) v))
    (present : ∀ x∈{z∈closure Ω | ψ z=ψ y},totalPressure p B =ᶠ[𝓝 x] fun v =>
      H (offset ψ (ψ y) v)+(offset ψ (ψ y) v)^(n+1)*f v)
    (different : ∃ x∈{z∈closure Ω | ψ z=ψ y},∃ w∈{z∈closure Ω | ψ z=ψ y},f x≠f w) :
    ∀ ε>0,∃ x∈{z∈closure Ω | ψ z=ψ y},∃ L M : ℝ,|M|<ε ∧ CoefficientGerm B p ψ L M x := by
  let S := {z∈closure Ω | ψ z=ψ y}
  obtain ⟨_,ins,rs⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  have uf (x : V) (hx : x∈S) := (quotient_identities dom eq qs (ins hx) (rs x hx) (ψ y)
    (n+1) H (sf x hx) (sh x hx) (present x hx)).2.1.self_of_nhds
  obtain ⟨γ,a,b,c,ac,cb,path,ode,both,_,_,_,za,zb,_⟩ :=
    regular_level_minmax_turn dom eq qs iy ry (fun x hx => (sf x hx).self_of_nhds.differentiableAt (by simp)) uf different
  have neq : f (γ a)≠f (γ b) := both.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have yS : y∈S := ⟨subset_closure iy,rfl⟩
  obtain ⟨P,prof⟩ := qs.flux.pressureProfile
  have Tv (x : V) (hx : x∈S) : totalPressure p B x=H 0 := by
    simpa only [offset,hx.2,sub_self,zero_pow (Nat.succ_ne_zero n),zero_mul,add_zero] using (present x hx).self_of_nhds
  have hv (x : V) (hx : x∈S) : strength B x=strength B y := by
    have same : p x=p y := by rw [prof x hx.1,prof y yS.1,hx.2]
    have h := (Tv x hx).trans (Tv y yS).symm
    dsimp only [totalPressure] at h
    linarith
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
  have normal (t : ℝ) := (central_normals dom eq qs (ins (path t)) (rs _ (path t)) (ψ y)
    (path t).2 n H (sf _ (path t)) (sh _ (path t)) (present _ (path t))).1
  have shape : (∃ k : ℝ,k≠0 ∧ ∀ t,G (γ t)=k) ∨ (∃ d : ℝ,∀ t,G (γ t)=d+f (γ t)) := by
    cases n with
    | zero => exact Or.inr ⟨_,fun t => by simpa using normal t⟩
    | succ n => exact Or.inl ⟨_,higher_slope_nonzero dom eq qs iy ry n H sf sh present,fun t => by simpa using normal t⟩
  intro ε ep
  obtain ⟨t,_,nz,small⟩ := two_stationary_ends (fun t => d f t ((sf _ (path t)).self_of_nhds.differentiableAt (by simp)))
    (fun t => d v t ((Sv _ (path t)).differentiableAt (by simp))) za zb neq ce cq shape ep
  have ok := coefficient_germ dom eq qs (ins (path t)) (rs _ (path t)) (ψ y) (n+1) H
    (sf _ (path t)) (sh _ (path t)) (present _ (path t)) nz
  refine ⟨γ t,path t,_,_,?_,ok⟩
  rw [neg_div,abs_neg]
  exact small

#print axioms marks_of_division
end QSR.FrontCramer.Turn
