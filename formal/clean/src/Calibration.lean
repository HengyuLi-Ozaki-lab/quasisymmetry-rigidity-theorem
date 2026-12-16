import Assembly2

/-! Determine the three profile constants on true sections.
The one-variable representatives and the adapted chart remain hypotheses. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {q c K lam ε : ℝ} {P C : ℝ → ℝ} {F : Z → V} {z : Z}

def measured (r : Remaining) (K c q e : ℝ) (P C : ℝ → ℝ) : Remaining :=
  let L := pairing C c q e
  let H := pressure P c q e
  { r with
    K₀ := K
    C₂ := deriv (deriv L) 0/2
    n₂ := deriv (deriv H) 0 + (deriv L 0)^2 + deriv (deriv L) 0}

theorem smooth_normalizations (P C : ℝ → ℝ) (c q e : ℝ)
    (sp : ∀ᶠ t in 𝓝 e, ContDiffAt ℝ ∞ P t)
    (sc : ∀ᶠ t in 𝓝 e, ContDiffAt ℝ ∞ C t) :
    SmoothProfile (pressure P c q e) ∧ SmoothProfile (pairing C c q e) := by
  let f := fun t : ℝ => e+c*q^2*t
  have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have t : Tendsto f (𝓝 0) (𝓝 e) := by simpa [f] using h.continuous.continuousAt (x:=0) |>.tendsto
  exact ⟨(t.eventually sp).mono fun y hy => (hy.comp y h.contDiffAt).div_const _,
    (t.eventually sc).mono fun y hy => (hy.comp y h.contDiffAt).div_const _⟩

theorem profiles_at_mark (m : Mark Ω B Ψ) (r : Remaining)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (atF : At Ω u c q F z) (mark : F z = m.x)
    (pm : ∀ x ∈ closure Ω, p x = P (Ψ x))
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] m.x] C ∘ Ψ)
    (sp : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t)
    (sc : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t) :
    q^2 = m.h ∧ Profiles (m.params (measured r K c q (Ψ m.x) P C)) c q (Ψ m.x) P C := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  have hz : grad Ψ (F z) = 0 := by rw [mark]; exact reg.2.1
  have ps : ContDiffAt ℝ 1 P (Ψ (F z)) := by rw [mark]; exact sp.self_of_nhds.of_le (by simp)
  have cs : ContDiffAt ℝ 1 C (Ψ (F z)) := by rw [mark]; exact sc.self_of_nhds.of_le (by simp)
  have rep : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F z] C ∘ Ψ := by rw [mark]; exact cm
  have sl := atF.axis_pairing_slope ho he hq ax hz pm rep ps cs
  have sr := ax.pressure_slope (subset_closure atF.inside) hz pm (ps.differentiableAt le_rfl)
  obtain ⟨dh,dl⟩ := ax.matches m.laws (subset_closure reg.1) reg.2.1
  obtain ⟨dp,dc⟩ := atF.profile_rates (ψ:=Ψ) (Ψ m.x) (ps.differentiableAt le_rfl) (cs.differentiableAt le_rfl)
  have zero : flux Ψ c q (Ψ m.x) F z = 0 := by simp [flux,mark]
  rw [zero,sr] at dp
  rw [zero,sl] at dc
  have c0 := (atF.profile_equations ho he hq (Ψ m.x)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using pm y (subset_closure hy)) rep ps cs).1
  rw [zero,(atF.axis_source he ax hz).2.2.1] at c0
  obtain ⟨a,b⟩ := smooth_normalizations P C c q _ sp sc
  refine ⟨dh.symm,a,b,c0.symm,?_,?_,?_,?_⟩
  · simpa only [c₁,Mark.params,measured,dl] using dc.deriv
  · simp only [Mark.params,measured]; ring
  · simp only [Mark.params,measured,c₁,dl,dp.deriv]; ring
  · simp only [Mark.params,measured,c₁,dl,dc.deriv]; ring

/-- No zero-order pairing or first derivative constraints in this input.
The free fields of r that are read are the 19 coefficients of five forms. -/
def Mark.MeasuredSections (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar) (K c q : ℝ) : Prop :=
  ∃ (P C : ℝ → ℝ) (F : Z → V) (A : m.interval → Axes) (l : Fin 5 → ℝ)
    (x : Position ℝ m.interval 2) (y : Position ℝ m.interval 3) (z : Position ℝ m.interval 4)
    (r : Remaining),
    (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t) ∧
    ∀ i : m.interval, F (i.val,0) = m.path i.val ∧
      let d := m.params (measured r K c q (Ψ m.x) P C)
      SectionData Ω B u p Ψ d l (immersion d x y z) c q (Ψ m.x) P C i i.val (A i) F

theorem Mark.sections_of_measured (m : Mark Ω B Ψ) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (h : m.MeasuredSections u p K c q) :
    ∃ r, m.Sections u p r := by
  obtain ⟨P,C,F,A,l,x,y,z,r,pm,sp,sc,g⟩ := h
  let i : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have origin : m.path i.val = m.x := by simpa [i,Mark.path,unitCurve] using m.arc.mark
  have hit := (g i).1.trans origin
  have atF := (g i).2.regular.self_of_nhds.1
  have cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] m.x] C ∘ Ψ := by
    rw [← hit]
    exact (g i).2.reps.self_of_nhds.2.1
  obtain ⟨q2,b⟩ := profiles_at_mark m r ho he hq ax atF hit pm cm sp sc
  exact ⟨measured r K c q (Ψ m.x) P C,c,q,Ψ m.x,P,C,F,A,l,x,y,z,q2,b,g⟩

def MeasuredLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ m : Mark Ω B Ψ, Ready u m ∧ m.MeasuredSections u p K c q

theorem sectionLift_of_measured (lift : MeasuredLift) : SectionLift := by
  intro O F P f v ho he hq cir
  obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
  obtain ⟨m,ready,w⟩ := lift O F P f v ho he hq c q K lam e ax cir
  obtain ⟨r,g⟩ := m.sections_of_measured ho he hq ax w
  exact ⟨m,r,ready,g⟩

theorem conjectureA_of_measured (lift : MeasuredLift) (ord : ExcludeOrdinary)
    (deg : ExcludePinney) (est : QSR.Source.SourceInput) : ConjectureA :=
  conjectureA_iff_periodic_and_weighted.mpr
    ⟨noReady_iff_sections.mpr ⟨sectionLift_of_measured lift,ord,deg⟩,
      weightedWitnesses_of_collarBound (QSR.Source.collarBound_of_source est)⟩

end QSR.Integration
