import QSR.Release2.base.t1_projection_green

/-! Compact radial windows for an arbitrary physical punctured test. -/
noncomputable section
namespace T1PhysicalMode
open QSR.LocalJet QSR.Target MeasureTheory Set Filter Function MvPolynomial Matrix
open scoped Topology ContDiff
open private polar_length from QSR.TokamakSphericalEnergy

def radius (t : ℝ) := Real.exp (-t)
def angular (P : MvPolynomial (Fin 3) ℝ) (u : Scalar) (r : ℝ) :=
  ∫ θ, u (r • tokamakSpherePoint θ)*tokamakAngularField P θ ∂tokamakSphereMeasure
def modeC (P : MvPolynomial (Fin 3) ℝ) (u : Scalar) (t : ℝ) :=
  Real.sqrt (radius t)*angular P u (radius t)
def modeB (P : MvPolynomial (Fin 3) ℝ) (u : Scalar) (t : ℝ) :=
  (radius t)^2*Real.sqrt (radius t)*angular P (tokamakLaplacian u) (radius t)
def radialWindow (u : Scalar) : Set ℝ := (fun x : V => -Real.log (cartLength x)) '' tsupport u

private theorem lap_zero {f : Scalar} {x : V} (n : x ∉ tsupport f) : tokamakLaplacian f x = 0 := by
  have h := not_mem_tsupport_iff_eventuallyEq.mp n
  have d : fderiv ℝ f =ᶠ[𝓝 x] 0 := by simpa using h.fderiv (𝕜:=ℝ)
  simp [tokamakLaplacian,d.fderiv_eq (𝕜:=ℝ)]

theorem test_radial_window {u : Scalar} {R : ℝ} (cu : HasCompactSupport u)
    (support : ∀ x ∈ tsupport u, 0 < cartLength x ∧ cartLength x < R) :
    IsCompact (radialWindow u) ∧ radialWindow u ⊆ Ioi (-Real.log R) ∧
      ∀ (P : MvPolynomial (Fin 3) ℝ) t, t ∉ radialWindow u → modeC P u t = 0 ∧ modeB P u t = 0 := by
  have lc : Continuous cartLength := Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)
  refine ⟨cu.image_of_continuousOn (lc.continuousOn.log (fun x hx => (support x hx).1.ne') |>.neg),?_,?_⟩
  · rintro t ⟨x,hx,rfl⟩
    exact neg_lt_neg (Real.log_lt_log (support x hx).1 (support x hx).2)
  intro P t outside
  have n (θ : TokamakUnitSphere) : radius t • tokamakSpherePoint θ ∉ tsupport u := by
    intro m
    have r : cartLength (radius t • tokamakSpherePoint θ) = radius t := polar_length θ ⟨radius t,Real.exp_pos _⟩
    exact outside ⟨_,m,by change -Real.log (cartLength (radius t • tokamakSpherePoint θ)) = t; rw [r]; simp [radius]⟩
  have z (θ : TokamakUnitSphere) : u (radius t • tokamakSpherePoint θ) = 0 :=
    (not_mem_tsupport_iff_eventuallyEq.mp (n θ)).self_of_nhds
  simp [modeC,modeB,angular,z,fun θ => lap_zero (n θ)]

#print axioms test_radial_window
end T1PhysicalMode
