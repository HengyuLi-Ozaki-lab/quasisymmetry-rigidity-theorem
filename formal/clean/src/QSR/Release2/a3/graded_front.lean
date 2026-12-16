import QSR.Release2.a1.closed_output

/-! Exact finite-type and smooth continuation obligations for the canonical
rotation. The iterated transverse jet is normalized by the original flux. -/
noncomputable section
namespace QSR.GradedFront
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.TransverseFlux
open QSR.Rotation QSR.RotationVariation QSR.TokamakMeridionalObstruction Matrix Set Filter
open scoped Topology ContDiff

/-- Applied only at regular levels. The smooth vector field near each point
is the flux gradient divided by its squared Euclidean norm. -/
def normalJet (ψ f : Scalar) : ℕ → Scalar
  | 0 => f
  | n+1 => fun x => fderiv ℝ (normalJet ψ f n) x (fluxNormal ψ x)

theorem first_normal_flux {ψ : Scalar} {w : V} (reg : grad ψ w≠0) :
    normalJet ψ ψ 1 w=1 := by
  change fderiv ℝ ψ w (fluxNormal ψ w)=1
  rw [←eval_grad,fluxNormal,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr reg)]

def level (Ω : Set V) (ψ : Scalar) (w : V) : Set V := {y∈closure Ω | ψ y=ψ w}

def vanishes (Ω : Set V) (ψ f : Scalar) (w : V) : Prop := ∀ y∈level Ω ψ w, f y=0

def constant (Ω : Set V) (ψ f : Scalar) (w : V) : Prop := ∀ y∈level Ω ψ w, f y=f w

/-- First failure of a property at positive order. In particular its
zeroth-order premise actually holds. -/
def firstPositiveFailure (P : ℕ → Prop) : Prop :=
  ∃ j : ℕ, 0<j ∧ (∀ i<j, P i) ∧ ¬ P j

def finiteC (Ω : Set V) (B u : Field) (ψ : Scalar) (w : V) : Prop :=
  firstPositiveFailure (fun j => vanishes Ω ψ (normalJet ψ (pairing B u) j) w)

def flatC (Ω : Set V) (B u : Field) (ψ : Scalar) (w : V) : Prop :=
  ∀ j, vanishes Ω ψ (normalJet ψ (pairing B u) j) w

def finiteH (Ω : Set V) (B : Field) (ψ : Scalar) (w : V) : Prop :=
  firstPositiveFailure (fun j => constant Ω ψ (normalJet ψ (strength B) j) w)

def flatH (Ω : Set V) (B : Field) (ψ : Scalar) (w : V) : Prop :=
  ∀ j, constant Ω ψ (normalJet ψ (strength B) j) w

def marked (Ω : Set V) (B u : Field) (ψ : Scalar) (w : V) : Prop :=
  ∃ y∈level Ω ψ w, B y ⬝ᵥ u y≠0 ∧ alongB B y≠0

def FiniteType (Ω : Set V) (B u : Field) (ψ : Scalar) : Prop :=
  ∀ w∈Ω, grad ψ w≠0 → marked Ω B u ψ w ∨ finiteC Ω B u ψ w ∨ finiteH Ω B ψ w

def symmetrySet (B : Field) (ψ : Scalar) (a o : V) : Set V :=
  {y | variation (K a o) B y=0 ∧ act (K a o) ψ y=0}

/-- Only the strict inner side has open zero germs. No part of the desired
outer-side zero neighbourhood is included in the premises. -/
structure LowerSide (Ω : Set V) (B : Field) (ψ : Scalar) (a o : V) (α : ℝ) (w : V) : Prop where
  axisValue : ∀ y∈closure Ω, grad ψ y=0 → ψ y=α
  inside : w∈Ω
  regular : grad ψ w≠0
  away : 0 < |ψ w-α|
  lower : ∀ y∈closure Ω, |ψ y-α| < |ψ w-α| → symmetrySet B ψ a o∈𝓝 y

def Crosses (Ω : Set V) (B : Field) (ψ : Scalar) (a o : V) (P : V → Prop) : Prop :=
  ∀ α w, LowerSide Ω B ψ a o α w → P w → symmetrySet B ψ a o∈𝓝 w

structure FiniteCrossings (Ω : Set V) (B u : Field) (ψ : Scalar) (a o : V) : Prop where
  finiteC_varyingH : Crosses Ω B ψ a o
    (fun w => finiteC Ω B u ψ w ∧ ¬constant Ω ψ (strength B) w)
  finiteH_anyC : Crosses Ω B ψ a o (finiteH Ω B ψ)
  finiteC_flatH : Crosses Ω B ψ a o (fun w => finiteC Ω B u ψ w ∧ flatH Ω B ψ w)

structure FlatCrossings (Ω : Set V) (B u : Field) (ψ : Scalar) (a o : V) : Prop where
  flatC_varyingH : Crosses Ω B ψ a o
    (fun w => flatC Ω B u ψ w ∧ ¬constant Ω ψ (strength B) w)
  flatH_nonzeroC_or_flatC : Crosses Ω B ψ a o
    (fun w => flatH Ω B ψ w ∧ ((∀ y∈level Ω ψ w, B y ⬝ᵥ u y≠0) ∨ flatC Ω B u ψ w))

private theorem all_or_first {P : ℕ→Prop} (zero : P 0) : (∀ j,P j) ∨ firstPositiveFailure P := by
  classical
  by_cases every : ∀ j, P j
  · exact Or.inl every
  push_neg at every
  let j := Nat.find every
  have bad : ¬ P j := Nat.find_spec every
  have pos : 0<j := Nat.pos_of_ne_zero (fun e => bad (e ▸ zero))
  exact Or.inr ⟨j,pos,fun i lt => not_not.mp (Nat.find_min every lt),bad⟩

/-- The remaining alternatives for C on a genuine complete regular level.
The physical constancy of B·u on the level includes rational orbits. -/
theorem pairing_trichotomy {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) {w : V} (hw : w∈Ω) (reg : grad ψ w≠0) :
    (∀ y∈level Ω ψ w, B y ⬝ᵥ u y≠0) ∨ finiteC Ω B u ψ w ∨ flatC Ω B u ψ w := by
  have levels := strongQS_regular_level_pairing ho he q hw reg
  by_cases zero : B w ⬝ᵥ u w=0
  · have first : vanishes Ω ψ (pairing B u) w := fun y hy => (levels y hy.1 hy.2).trans zero
    exact Or.inr (all_or_first (P:=fun j => vanishes Ω ψ (normalJet ψ (pairing B u) j) w) first).symm
  · exact Or.inl (fun y hy => (levels y hy.1 hy.2).trans_ne zero)

/-- Covers also the case of rational magnetic orbits. -/
theorem crosses_marked {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) (a o : V) :
    Crosses Ω B ψ a o (marked Ω B u ψ) := by
  intro α w side existsMark
  obtain ⟨z,hz,nz,g⟩ := existsMark
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho q.flux side.inside side.regular
  have d : |ψ z-α|=|ψ w-α| := congrArg (fun t => |t-α|) hz.2
  apply strongQS_regular_front_whole_surface ho he q a o (α:=α) (inside hz) (regular z hz)
    (d.symm ▸ side.away) (fun y hy close => side.lower y hy (d ▸ close))
    (mul_ne_zero nz g) w (subset_closure side.inside) hz.2.symm

private theorem crosses_from_output {Ω : Set V} {B : Field} {p ψ : Scalar}
    {a o : V} (ho : Domain Ω) (he : Equilibrium Ω B p) (f : Flux Ω B p ψ)
    (out : ClosedRotationOutput Ω B p ψ a o) (P : V → Prop) : Crosses Ω B ψ a o P := by
  intro α w side _
  filter_upwards [ho.isOpen.mem_nhds side.inside] with z hz using
    closedRotationOutput_invariance ho he f out z (subset_closure hz)

private theorem finiteC_pass {Ω : Set V} {B u : Field} {ψ : Scalar} {a o : V}
    (f : FiniteCrossings Ω B u ψ a o) {α : ℝ} {w : V} (side : LowerSide Ω B ψ a o α w)
    (cf : finiteC Ω B u ψ w) : symmetrySet B ψ a o∈𝓝 w := by
  by_cases base : constant Ω ψ (strength B) w
  · rcases all_or_first (P:=fun j => constant Ω ψ (normalJet ψ (strength B) j) w) base with allH | first
    · exact f.finiteC_flatH α w side ⟨cf,allH⟩
    · exact f.finiteH_anyC α w side first
  · exact f.finiteC_varyingH α w side ⟨cf,base⟩

/-- Finite type admits a zero of C of finite order even when *every*
transverse strength jet is constant on that same surface. -/
theorem finite_type_output_iff {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ha : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (ft : FiniteType Ω B u ψ) :
    ClosedRotationOutput Ω B p ψ a o ↔ FiniteCrossings Ω B u ψ a o := by
  constructor
  · intro out
    exact ⟨crosses_from_output ho he q.flux out _,crosses_from_output ho he q.flux out _,
      crosses_from_output ho he q.flux out _⟩
  · intro f
    apply (strongQS_circular_output_iff_degenerate_front_extension ho he q ha rp circle).2
    intro α ax w hw reg away lower _ _
    let side : LowerSide Ω B ψ a o α w := ⟨ax,hw,reg,away,lower⟩
    rcases ft w hw reg with mark | cf | hf
    · exact crosses_marked ho he q a o α w side mark
    · exact finiteC_pass f side cf
    · exact f.finiteH_anyC α w side hf

/-- No finite-type hypothesis. These three finite-order and two flat local
obligations exhaust the original two whole-surface stopping alternatives. -/
theorem smooth_output_iff {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ha : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ClosedRotationOutput Ω B p ψ a o ↔
      FiniteCrossings Ω B u ψ a o ∧ FlatCrossings Ω B u ψ a o := by
  constructor
  · intro out
    have pass := crosses_from_output ho he q.flux out
    exact ⟨⟨pass _,pass _,pass _⟩,⟨pass _,pass _⟩⟩
  · rintro ⟨f,flat⟩
    apply (strongQS_circular_output_iff_degenerate_front_extension ho he q ha rp circle).2
    intro α ax w hw reg away lower _ deg
    let side : LowerSide Ω B ψ a o α w := ⟨ax,hw,reg,away,lower⟩
    by_cases cf : finiteC Ω B u ψ w
    · exact finiteC_pass f side cf
    by_cases hc : constant Ω ψ (strength B) w
    · rcases all_or_first (P:=fun j => constant Ω ψ (normalJet ψ (strength B) j) w) hc with allH | first
      · apply flat.flatH_nonzeroC_or_flatC α w side
        refine ⟨allH,?_⟩
        rcases pairing_trichotomy ho he q hw reg with nz | finite | allC
        · exact Or.inl nz
        · exact False.elim (cf finite)
        · exact Or.inr allC
      · exact f.finiteH_anyC α w side first
    · have c₀ : vanishes Ω ψ (pairing B u) w := deg.resolve_right hc
      have allC := (all_or_first (P:=fun j => vanishes Ω ψ (normalJet ψ (pairing B u) j) w) c₀).resolve_right cf
      exact flat.flatC_varyingH α w side ⟨allC,hc⟩

theorem finiteType_of_N {Ω : Set V} {B u : Field} {ψ : Scalar}
    (condition : NondegenerateFluxSurfaces Ω B u ψ) : FiniteType Ω B u ψ := by
  intro w hw wr
  obtain ⟨y,hy,lev,nz,g⟩ := condition w hw wr
  exact Or.inl ⟨y,⟨hy,lev⟩,nz,g⟩

/-- Direct finite-type consumer with a reversed normal. Its crossing hypotheses
are supplied by one marked point per level and the physical M-b theorem. -/
theorem reversed_Solovev_consumer :
    ClosedRotationOutput QSR.ControlWitness.omega QSR.ControlWitness.B QSR.ControlWitness.p
      QSR.ControlWitness.psi (-QSR.ControlWitness.axisNormal) 0 := by
  let M := QSR.ControlWitness.witness_condition_N
  have circ (y : V) : (y∈closure QSR.ControlWitness.omega ∧ grad QSR.ControlWitness.psi y=0) ↔
      (-QSR.ControlWitness.axisNormal) ⬝ᵥ (y-0)=0 ∧ (y-0) ⬝ᵥ (y-0)=(1:ℝ) := by
    simpa only [neg_dotProduct,neg_eq_zero] using QSR.ControlWitness.witness_circle y
  have pass (P : V → Prop) : Crosses QSR.ControlWitness.omega QSR.ControlWitness.B
      QSR.ControlWitness.psi (-QSR.ControlWitness.axisNormal) 0 P := by
    intro α w side _
    obtain ⟨z,hz,lev,Bu,d⟩ := M w side.inside side.regular
    exact crosses_marked QSR.ControlWitness.witness_domain QSR.ControlWitness.equilibrium
      QSR.ControlWitness.strong_qs _ _ α w side ⟨z,⟨hz,lev⟩,Bu,d⟩
  apply (finite_type_output_iff QSR.ControlWitness.witness_domain QSR.ControlWitness.equilibrium
    QSR.ControlWitness.strong_qs (neg_ne_zero.mpr QSR.ControlWitness.axis_normal_nonzero)
    zero_lt_one circ (finiteType_of_N M)).2
  exact ⟨pass _,pass _,pass _⟩

#print axioms reversed_Solovev_consumer
#print axioms first_normal_flux
#print axioms pairing_trichotomy
#print axioms crosses_marked
#print axioms finite_type_output_iff
#print axioms smooth_output_iff
#print axioms finiteType_of_N
end QSR.GradedFront
