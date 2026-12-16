import QSR.TokamakHighEnergy
import QSR.TokamakPhysicalWeight

/-! High-curvature estimates for the original nondivergence operator, including
the uniform selection of the physical patch from the equilibrium hypotheses. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator Matrix Filter Set MeasureTheory
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private integrate_near_test matrixAction div_smooth from QSR.TokamakRellich
open private high_continuous from QSR.TokamakHighEnergy

private theorem drift_smooth {A : V → Jet} {x : V} (ha : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (drift A) x := by
  unfold drift
  apply ContDiffAt.sum
  intro i _
  have da := (ha.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := basisVec i))
  exact (ContinuousLinearMap.proj i : Jet →L[ℝ] V).contDiff.contDiffAt.comp x da

private theorem zero_derivatives {f : Scalar} {x : V} (h : f =ᶠ[𝓝 x] 0) (A : V → Jet) (c : Coefficients) :
    grad f x = 0 ∧ div (flux A f) x = 0 ∧ tokamakPrincipalAction c f x = 0 := by
  have gz : grad f =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with y d
    ext i; simp [grad,d]
  have fz : flux A f =ᶠ[𝓝 x] 0 := by
    filter_upwards [gz] with y z; simp [flux,z]
  have d2 (i j : Fin 3) : derivative (.second i j) f x = 0 := by
    have zj : cartesianPartial j f =ᶠ[𝓝 x] 0 := by
      filter_upwards [h.fderiv (𝕜:=ℝ)] with y d
      simp [cartesianPartial,d]
    simp [derivative,cartesianPartial,zj.fderiv_eq (𝕜:=ℝ)]
  exact ⟨gz.self_of_nhds,by simp [div,fieldJet,trace,diag,fz.fderiv_eq (𝕜:=ℝ)],by simp [tokamakPrincipalAction,d2]⟩

theorem physical_high_energy {B : Field} {p α : Scalar} {L k M : ℝ} {o : V} {v : Scalar}
    (cw : HasCompactSupport v) (sv : ContDiff ℝ ∞ v)
    (data : ∀ x ∈ tsupport v, let r := cartLength (x-o); let h := k*r; let s := L-h
      let A := tokamakPrincipalMatrix B p α
      0 < r ∧ 84 ≤ h ∧ h ≤ s ∧ 128*M*r*s ≤ h ∧ M*r ≤ 1/4 ∧
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M) :
    let A := tokamakPrincipalMatrix B p α
    let c := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    let φ := radialPhase L k o
    let S := symPart A (energy A φ) v
    let T := skewPart (flux A φ) v
    let J := highDensity L k o v
    let u := fun x => Real.exp (-φ x)*v x
    (∫ x, (S x)^2/2 + (T x)^2 + J x) - (∫ x, J x)/4 ≤
      2*∫ x, (Real.exp (φ x)*tokamakPrincipalAction c u x)^2 := by
  intro A c φ S T J u
  let F := fun x => Real.exp (φ x)*div (flux A u) x
  let D := fun x => Real.exp (φ x)*(drift A x ⬝ᵥ grad u x)
  let N := fun x => Real.exp (φ x)*tokamakPrincipalAction c u x
  have local_zero {x : V} (hx : x ∉ tsupport v) : v =ᶠ[𝓝 x] 0 ∧ u =ᶠ[𝓝 x] 0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp hx
    refine ⟨z,?_⟩
    filter_upwards [z] with y hy; simp [u,hy]
  have off {x : V} (hx : x ∉ tsupport v) : F x = 0 ∧ D x = 0 ∧ N x = 0 ∧ J x = 0 := by
    obtain ⟨vz,uz⟩ := local_zero hx
    obtain ⟨g,f,n⟩ := zero_derivatives uz A c
    have vgz := (zero_derivatives vz A c).1
    simp [F,D,N,J,highDensity,g,f,n,vgz,vz.self_of_nhds,cartLength]
  have ident (x : V) : F x = N x + D x := by
    by_cases hx : x ∈ tsupport v
    · obtain ⟨hr,_,_,_,_,sa,_⟩ := data x hx
      have su : ContDiffAt ℝ ∞ u x := (radial_phase_smooth L k o x hr).neg.exp.mul sv.contDiffAt
      dsimp only [F,N,D]
      rw [physical_divergence_expansion (sa.differentiableAt (by simp)) su,mul_add]
    obtain ⟨f,d,n,_⟩ := off hx
    simp [f,d,n]
  have regs {x : V} (hx : x ∈ tsupport v) :
      ContinuousAt F x ∧ ContinuousAt D x ∧ ContinuousAt N x ∧ ContinuousAt J x := by
    obtain ⟨hr,_,_,_,_,sa,_⟩ := data x hx
    have ph := radial_phase_smooth L k o x hr
    have su : ContDiffAt ℝ ∞ u x := ph.neg.exp.mul sv.contDiffAt
    have gu := coordGradient.contDiff.contDiffAt.comp x (su.fderiv_right (m := ∞) (by simp))
    have flu : ContDiffAt ℝ ∞ (flux A u) x := (matrixAction.contDiff.contDiffAt.comp x sa).clm_apply gu
    have f : ContinuousAt F x := (Real.continuous_exp.continuousAt.comp ph.continuousAt).mul
      (div_smooth flu).continuousAt
    have d : ContinuousAt D x := (Real.continuous_exp.continuousAt.comp ph.continuousAt).mul
      (((dotCLM.contDiff.contDiffAt.comp x (drift_smooth sa)).clm_apply gu).continuousAt)
    have eq : N = fun x => F x-D x := funext fun x => by linarith only [ident x]
    exact ⟨f,d,by rw [eq]; exact f.sub d,high_continuous sv.contDiffAt hr⟩
  have integr (g : Scalar) (near : ∀ x ∈ tsupport v, ContinuousAt g x)
      (van : ∀ x ∉ tsupport v, g x = 0) : Integrable g := by
    apply integrate_near_test cw near
    intro x hx
    filter_upwards [isClosed_tsupport (f:=v) |>.isOpen_compl |>.mem_nhds hx] with y hy
    exact van y hy
  have fint : Integrable (fun x => (F x)^2) := integr _ (fun _ hx => (regs hx).1.pow 2)
    (fun _ hx => by simp [(off hx).1])
  have nint : Integrable (fun x => (N x)^2) := integr _ (fun _ hx => (regs hx).2.2.1.pow 2)
    (fun _ hx => by simp [(off hx).2.2.1])
  have jint : Integrable J := integr _ (fun _ hx => (regs hx).2.2.2) (fun _ hx => (off hx).2.2.2)
  have point (x : V) : (F x)^2 ≤ 2*(N x)^2+(1/4)*J x := by
    by_cases hx : x ∈ tsupport v
    · obtain ⟨hr,hi,cap,_,small,_,control⟩ := data x hx
      have d := radial_drift_absorption control hr small hi cap (sv.contDiffAt.differentiableAt (by simp))
      change 8*(D x)^2 ≤ _ at d
      have eq : 8*(D x)^2 ≤ J x := d.trans_eq (by dsimp only [J,highDensity]; ring)
      rw [ident]; nlinarith only [eq,sq_nonneg (N x-D x)]
    obtain ⟨f,_,n,j⟩ := off hx
    simp [f,n,j]
  have cmp := integral_mono fint ((nint.const_mul 2).add (jint.const_mul (1/4))) point
  change (∫ x, (F x)^2) ≤ ∫ x, 2*(N x)^2+(1/4)*J x at cmp
  rw [integral_add (nint.const_mul 2) (jint.const_mul (1/4)),integral_const_mul,integral_const_mul] at cmp
  have old := @adapted_high_energy A L k M o v cw sv (fun x hx => by
    obtain ⟨h1,h2,h3,h4,_,smooth,ctrl⟩ := data x hx
    exact ⟨h1,h2,h3,h4,smooth,tokamak_principal_matrix_symmetric _ _ _ _,ctrl⟩)
  change (∫ x, (S x)^2/2+(T x)^2+J x) ≤ ∫ x, (F x)^2 at old
  change _ ≤ 2*∫ x, (N x)^2
  linarith only [old,cmp]

/-- Original-field entry point. The same α, physical fourth-order constant
and ball serve every admissible high-sector test and every large parameter. -/
theorem strongQS_axis_high_carleman {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ α : Scalar, ∀ o ∈ closure Ω, grad ψ o = 0 →
      ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ a : ℝ, 128*M+1 ≤ a → ∃ R > 0,
      R ≤ 1/(2*a) ∧ (∀ x, cartLength (x-o) < R → x ∈ Ω ∧ TokamakFourthOrderBounds B p α x C) ∧
      ∀ L > 0, ∀ v : Scalar, HasCompactSupport v → ContDiff ℝ ∞ v →
        (∀ x ∈ tsupport v, cartLength (x-o) < R ∧ 84 ≤ a*L*cartLength (x-o)) →
        let A := tokamakPrincipalMatrix B p α
        let c := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
        let φ := radialPhase L (a*L) o
        let S := symPart A (energy A φ) v
        let T := skewPart (flux A φ) v
        let J := highDensity L (a*L) o v
        let f := fun x => Real.exp (-φ x)*v x
        (∫ x, (S x)^2/2+(T x)^2+J x) - (∫ x, J x)/4 ≤
          2*∫ x, (Real.exp (φ x)*tokamakPrincipalAction c f x)^2 := by
  obtain ⟨α,axis⟩ := strongQS_axis_weight_ball ho he hq
  refine ⟨α,?_⟩
  intro o hx hc
  obtain ⟨M,C,mpos,cpos,rad⟩ := axis o hx hc
  refine ⟨M,C,mpos,cpos,?_⟩
  intro a ha
  obtain ⟨R,rpos,small,ball⟩ := rad a ha
  refine ⟨R,rpos,small,fun x hy => ⟨(ball x hy).1,(ball x hy).2.1⟩,?_⟩
  intro L lp v compact sv support
  apply physical_high_energy (M:=M) compact sv
  intro x mark
  obtain ⟨inside,hi⟩ := support x mark
  obtain ⟨_,_,smooth,control,sr,params⟩ := ball x inside
  obtain ⟨_,cap,budget⟩ := params L lp
  have pos : 0 < cartLength (x-o) := by
    by_contra! zero
    have eq := le_antisymm zero (Real.sqrt_nonneg _)
    rw [eq,mul_zero] at hi
    norm_num at hi
  exact ⟨pos,hi,cap,budget,sr,smooth,control⟩

#print axioms physical_high_energy
#print axioms strongQS_axis_high_carleman
end QSR.TokamakRellich
