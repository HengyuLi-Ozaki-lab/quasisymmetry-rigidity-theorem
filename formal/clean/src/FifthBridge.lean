import FifthExtract
import FifthTest

/-! A purely pointwise sufficient condition. No physical or differential
hypothesis is included in Sums. There are 6+6+5+5 scalar equalities. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Target QSR.LocalJet QSR.Projection.Gauged

def Sums : Prop :=
  ∀ (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ),
    (∀ j, j ≤ 5 → rad5 p z e g j = 0) ∧
    (∀ j, j ≤ 5 → lon5 p z e g j = 0) ∧
    (∀ j, j ≤ 4 → vol5 p z e g j = 0) ∧
    (∀ j, j ≤ 4 → (p.x^2)^5 * rot5 p z e g j = row p.c p.M p.t z e (p.x^2) p.y j)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}

theorem row_one (p : AtPoint) (z : High) (e : Extra) :
    row p.c p.M p.t z e (p.x^2) p.y 1 = 0 := by
  simp [row,cleared_sum,L,N]

theorem Sums.point (sums : Sums) (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ) :
    Step.Test 3 p (setup p z e g) (pos p z e) (motion p z e) (mag5 p z e g) := by
  obtain ⟨a,b,c,d⟩ := sums p z e g
  exact point5 p z e g a b c ((mul_eq_zero.mp ((d 1 (by decide)).trans
    (row_one p z e))).resolve_left (pow_ne_zero _ (pow_ne_zero _ p.hx.ne')))

theorem Sums.measured (sums : Sums) (n : Normal m r) (t : Step.ThroughFive h pin r) :
    Five (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) := by
  obtain ⟨l,a,g,_,compare,_⟩ := Step.through_five_test t
  let z := high (normalized m r)
  let e := extra l g a
  let X : ℝ → Jets := fun s => pos (atTime h pin s) z e
  let Y : ℝ → Jets := fun s => motion (atTime h pin s) z e
  let G : ℝ → Jets := fun s => mag5 (atTime h pin s) z e g
  let D := Step.chart5 (normalized m r) l g a (Step.desired5 (normalized m r) l)
  have same (s : ℝ) : D = setup (atTime h pin s) z e g :=
    actual_setup n t.1.1.1 l g a s
  have fit : Step.Trial 3 (atTime h pin) D X Y G := by
    refine ⟨?_,fun s k _ _ j => (position_rate h pin z e s k j).differentiableAt,?_⟩
    · intro s
      rw [same s]
      exact sums.point _ _ _ _
    · intro s k hk _ j
      simp only [X,Y,motion,flow3,if_neg (show k ≠ 0 by omega),
        (position_rate h pin z e s k j).deriv]
  obtain ⟨_,force⟩ := compare X Y G fit (fun s k hk j => pos_low _ _ _ k hk j)
  apply extract pin z e
  intro s j hj
  have zero : rot5 (atTime h pin s) z e g j = 0 := by
    unfold rot5
    rw [← same s]
    exact sub_eq_zero.mpr (force s j hj)
  have eq := (sums (atTime h pin s) z e g).2.2.2 j hj
  rw [zero,mul_zero,time_square] at eq
  exact eq.symm

theorem Sums.projection (sums : Sums) : ProjectionFive := by
  intro O B p Ψ u ho he hq mark q ready sec rows pp ent norm t
  exact sums.measured norm t

theorem Sums.impossible (sums : Sums) (ready : Ready u m) (caseP : Pivot.PinneyCase m)
    {p : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) : False := by
  obtain ⟨r,_,_,_,n,t⟩ := Step.permanent_five ready caseP ho he hq
  obtain ⟨q,cert⟩ := together t.1.2.1 (sums.measured n t)
  exact PinCert.no_modes caseP.signs.1 caseP.signs.2 cert

theorem Sums.reduction (sums : Sums) : QSR.Target.ConjectureA ↔
    Ord.NoFreeOrbit Ord.Lead.system ∧ QSR.Source.SourceWitnesses := by
  rw [conjectureA_iff_projection_five]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,sums.projection⟩,a.2⟩⟩

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
