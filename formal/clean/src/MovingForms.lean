import MovingFrame

/-! Recover the five scalar forms and the common fourth layer from measured
volume and magnetic minor on one disk. The radial condition is formulated
before the recovery, using only the second curl layer. -/
noncomputable section
namespace QSR.Integration.Moving
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def blank : Remaining := ⟨0,0,0,0,0,0,0,0⟩

def recover (m : Mark Ω B Ψ) (r : Remaining) (U W : Series ℝ) : Remaining :=
  {r with
    p₂ := fun i => W 2 i - U 2 i - c₁ (m.params r) * ψ (m.params r) 2 i
    m₂ := fun i => U 2 i
    f₃ := fun i => W 3 i - U 3 i
    m₃ := fun i => U 3 i
    f₄ := fun i => W 4 i - U 4 i}

def common (U : Series ℝ) (i : Fin 5) := U 4 i

def Low (U W : Series ℝ) : Prop :=
  U 0 0 = 1 ∧ W 0 0 = 1 ∧ U 1 0 = -1 ∧ W 1 0 = 1 ∧ U 1 1 = 0 ∧ W 1 1 = 0

theorem reconstruct (m : Mark Ω B Ψ) (r : Remaining) {f g : Plane → ℝ}
    (low : Low (coeff f) (coeff g)) :
    let d := m.params (recover m r (coeff f) (coeff g))
    Agree 4 (coeff f) (mass d (common (coeff f))) ∧
    Agree 4 (coeff g) (fluxI d (common (coeff f))) := by
  intro d
  obtain ⟨u0,w0,u1,w1,uy,wy⟩ := low
  have both (n : ℕ) (hn : n ≤ 4) (i : ℕ) :
      coeff f n i = mass d (common (coeff f)) n i ∧
      coeff g n i = fluxI d (common (coeff f)) n i := by
    by_cases hi : i ≤ n
    · interval_cases n
      · have : i = 0 := by omega
        subst i
        simp [mass,fluxI,current,density,form,term,ψ,u0,w0]
      · interval_cases i <;> norm_num [mass,fluxI,current,density,form,term,ψ,u1,w1,uy,wy]
      · simp [mass,fluxI,current,density,form,term,hi,d,Mark.params,recover,c₁,ψ]
        ring
      · simp [mass,fluxI,current,density,form,term,hi,d,Mark.params,recover,ψ]
      · simp [mass,fluxI,current,density,form,term,hi,d,Mark.params,recover,ψ,common]
    · rw [Taylor.support _ (by omega),Taylor.support _ (by omega)]
      interval_cases n <;>
        simp [mass,fluxI,current,density,form,term,ψ,hi,show i ≠ 0 by omega]
      all_goals simp [show i ≠ 2 by omega]
  exact ⟨fun n hn i => (both n hn i).1,fun n hn i => (both n hn i).2⟩

/-- The source depends on degrees at most two of U,W. No unknown form
enters the slopes when d is made from measured blank. -/
def rawRadial {ι : Type*} (d : Params ℝ ι) (U W : Series ℝ) : Series ℝ := fun n i =>
  if n = 3 ∧ i = 1 then d.K₀/2
  else if n = 4 ∧ 1 ≤ i ∧ i ≤ 3 then
    (-(conv (· * ·) U (slopeP d) + conv (· * ·) W (slopeC d))) 2 (i-1) / (4-(i:ℝ))
  else 0

theorem rawRadial_low {ι : Type*} (d : Params ℝ ι) {U W U' W' : Series ℝ}
    (mu : Agree 2 U U') (mw : Agree 2 W W') : rawRadial d U W = rawRadial d U' W' := by
  have pm := Agree.product (· * ·) mu (Agree.refl 2 (slopeP d))
  have cm := Agree.product (· * ·) mw (Agree.refl 2 (slopeC d))
  funext n i
  simp only [rawRadial,Pi.neg_apply,Pi.add_apply,pm 2 le_rfl (i-1),cm 2 le_rfl (i-1)]

theorem radial_recover (m : Mark Ω B Ψ) (r : Remaining) {U W : Series ℝ} (l : Fin 5 → ℝ)
    (hu : Agree 4 U (mass (m.params (recover m r U W)) l))
    (hw : Agree 4 W (fluxI (m.params (recover m r U W)) l)) :
    rawRadial (m.params r) U W = radialTarget (m.params (recover m r U W)) := by
  let d := m.params (recover m r U W)
  have h₁ : Agree 2 U (density d) := by
    intro n hn i
    rw [hu n (by omega) i]
    exact mass_low d l (d:=4) (by decide) n (by omega) i
  have h₂ : Agree 2 W (current d) := by
    intro n hn i
    rw [hw n (by omega) i]
    change fluxI d l n i = _
    simp [fluxI,form,show n ≠ 4 by omega]
  have eqn (i : ℕ) :
      (-(conv (· * ·) U (slopeP (m.params r)) + conv (· * ·) W (slopeC (m.params r)))) 2 i =
      curlTarget d 2 i := by
    have pm := Agree.product (· * ·) h₁ (Agree.refl 2 (slopeP (m.params r)))
    have cm := Agree.product (· * ·) h₂ (Agree.refl 2 (slopeC (m.params r)))
    simp only [Pi.neg_apply,Pi.add_apply,pm 2 le_rfl i,cm 2 le_rfl i]
    rfl
  funext n i
  unfold rawRadial radialTarget
  rw [eqn]
  rfl

end QSR.Integration.Moving

namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {m : Mark Ω B Ψ} {c q K : ℝ} {P C : ℝ → ℝ} {F : Z → V}

def Moving.massAt (F : Z → V) (s : ℝ) := coeff (fun z => M F (s,z))
def Moving.minorAt (B : Target.Field) (q : ℝ) (F : Z → V) (s : ℝ) :=
  coeff (fun z => I B q F (s,z))

/-- The gauge reads only K and layer two of the physical curl source at the mark.
No coefficients of any of the five scalar forms are input fields. -/
structure Moving.RawSlice (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar)
    (K c q : ℝ) (P C : ℝ → ℝ) (F : Z → V) (i : m.interval) : Prop where
  center : F (i.val,0) = m.path i.val
  smooth : Moving.Germ F i.val
  atF : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (i.val,z)
  xCol : col F Physical.X (i.val,0) = label B (m.path i.val) 1 0
  yCol : col F Physical.Y (i.val,0) = label B (m.path i.val) 0 1
  labels : ∀ᶠ z : Plane in 𝓝 0, flux Ψ c q (Ψ m.x) F =ᶠ[𝓝 (i.val,z)] morse m.a m.b
  reps : ∀ᶠ z : Plane in 𝓝 0, p =ᶠ[𝓝[Ω] F (i.val,z)] P ∘ Ψ ∧
    (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F (i.val,z)] C ∘ Ψ ∧
    ContDiffAt ℝ 1 P (Ψ (F (i.val,z))) ∧ ContDiffAt ℝ 1 C (Ψ (F (i.val,z)))
  sameM : Agree 4 (Moving.massAt F i.val) (Moving.massAt F 0)
  sameI : Agree 4 (Moving.minorAt B q F i.val) (Moving.minorAt B q F 0)
  gauge : Agree 4 (coeff (ray B q F i.val))
    (Moving.rawRadial (m.params (measured Moving.blank K c q (Ψ m.x) P C))
      (Moving.massAt F 0) (Moving.minorAt B q F 0))

def Mark.FormsSections (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar) (K c q : ℝ) : Prop :=
  ∃ (P C : ℝ → ℝ) (F : Z → V),
    (∀ y ∈ closure Ω, p y = P (Ψ y)) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t) ∧
    (∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t) ∧
    Moving.Low (Moving.massAt F 0) (Moving.minorAt B q F 0) ∧
    ∀ i, Moving.RawSlice m u p K c q P C F i

theorem Mark.frame_of_forms (h : m.FormsSections u p K c q) :
    m.FrameSections u p K c q := by
  obtain ⟨P,C,F,pm,sp,sc,low,slices⟩ := h
  let base := measured Moving.blank K c q (Ψ m.x) P C
  let U := Moving.massAt F 0
  let W := Moving.minorAt B q F 0
  let R := Moving.recover m base U W
  obtain ⟨hm,hi⟩ := Moving.reconstruct m base low
  have rg := Moving.radial_recover (U:=U) (W:=W) m base (Moving.common U) hm hi
  refine ⟨P,C,F,Moving.common U,R,pm,sp,sc,?_⟩
  intro i
  have g := slices i
  refine ⟨g.center,g.smooth,g.atF,g.xCol,g.yCol,g.labels,g.reps,
    g.sameM.trans hm,g.sameI.trans hi,?_⟩
  have gu : Agree 4 (coeff (ray B q F i.val)) (Moving.rawRadial (m.params base) U W) := g.gauge
  rw [rg] at gu
  exact gu

def FormsLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ m : Mark Ω B Ψ, Ready u m ∧ m.FormsSections u p K c q

theorem frameLift_of_forms (h : FormsLift) : FrameLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,ready,slices⟩ := h Ω B p Ψ u ho he hq c q K lam ε ax hit
  exact ⟨m,ready,m.frame_of_forms slices⟩

theorem measuredLift_of_forms (h : FormsLift) : MeasuredLift :=
  measuredLift_of_frame (frameLift_of_forms h)

#print axioms Moving.reconstruct
#print axioms Moving.rawRadial_low
#print axioms Moving.radial_recover
#print axioms Mark.frame_of_forms
#print axioms frameLift_of_forms
#print axioms measuredLift_of_forms

end QSR.Integration
