import LeadR

/-! First row solved. An arbitrary second remainder still has to be
identified with H on actual sections. The same model is used to test
the global periodic-orbit obstruction. -/

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet

structure Second where
  rem : Jet → ℝ
  smooth : ∀ x : Jet, 0 < x.1.1.1 → ContDiffAt ℝ 1 rem x

abbrev SecondModel := ℝ → ℝ → ℝ → Remaining → Second

def measuredR (c : Coeff) : Low → ℝ :=
  if c.a = 0 then 0 else lowR c

def model (choice : SecondModel) : Model := fun a b l r =>
  let c : Coeff := ⟨a,b,l,r.K₀,r.p₂⟩
  { a := a
    b := b
    lowR := measuredR c
    lowH := (choice a b l r).rem
    sr := by
      intro y hk
      unfold measuredR
      split
      · exact contDiffAt_const
      · exact lowR_smooth (by assumption) hk.ne'
    sh := (choice a b l r).smooth }

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem first (choice : SecondModel) (r : Remaining) (h : Ready u m) (s : m.interval) :
    (model choice m.a m.b m.lam r).rowR (jet m s.val) =
      scalarExpression (m.params r) s := by
  rw [scalar_affine r h s,Data.rowR]
  have rem : (model choice m.a m.b m.lam r).lowR = lowR (par m r) :=
    if_neg m.a_ne
  rw [rem]
  rfl

theorem actual (choice : SecondModel) (r : Remaining) (h : Ready u m) (s : ℝ) :
    (model choice m.a m.b m.lam r).rowR (jet m s) = R m r s := by
  have mem : s ∈ m.interval := by simp [Mark.interval,h.full]
  exact (first choice r h ⟨s,mem⟩).trans (actual_R m r ⟨s,mem⟩).symm

def SecondRep (choice : SecondModel) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r →
    (∃ s, Pivot.Ordinary m s) →
    ∀ s, Pivot.Ordinary m s →
      (model choice m.a m.b m.lam r).rowH (jet m s) (top m s) = H m r s

theorem scalarRep_of_second {choice : SecondModel} (hyp : SecondRep choice) :
    ScalarRep (model choice) := by
  intro O F p Ψ u ho he hq m r h sec ord
  exact ⟨rfl,rfl,fun s _ => first choice r h s,hyp O F p Ψ u ho he hq m r h sec ord⟩

end QSR.Integration.Ord.Lead
