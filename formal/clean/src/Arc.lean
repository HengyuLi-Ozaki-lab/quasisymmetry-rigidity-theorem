import LeadModel

/-! A nonconstant generator of the genuine analytic trajectory. -/
noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.LocalJet Filter Set
open scoped Topology

def FreeArc (f : ℝ → ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → U.Nonempty → (f '' U).Infinite ∧
    ∀ P : Polynomial ℂ, (∀ s ∈ U, P.eval (f s : ℂ) = 0) → P = 0

theorem free_of_analytic {f : ℝ → ℝ} (h : ∀ x, AnalyticAt ℝ f x)
    (var : ¬∃ c : ℝ, f = fun _ => c) : FreeArc f := by
  intro U op ne
  have inf : (f '' U).Infinite := by
    intro fin
    obtain ⟨x,hx⟩ := ne
    have nh : (f '' U \ {f x})ᶜ ∈ 𝓝 (f x) :=
      (fin.diff.isClosed.isOpen_compl).mem_nhds (fun a => a.2 rfl)
    have ge : f =ᶠ[𝓝 x] (fun _ => f x) := by
      filter_upwards [op.mem_nhds hx,(h x).continuousAt nh] with u hu hb
      by_contra bad
      exact hb ⟨mem_image_of_mem f hu,bad⟩
    apply var
    exact ⟨f x,AnalyticOnNhd.eq_of_frequently_eq (z₀:=x)
      (fun t _ => h t) (fun _ _ => analyticAt_const)
      (ge.filter_mono nhdsWithin_le_nhds).frequently⟩
  refine ⟨inf,?_⟩
  intro P van
  apply P.eq_zero_of_infinite_isRoot
  apply (inf.image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  exact van _ hs

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

theorem Orbit.generator (orb : Orbit m A) (h : Ready u m) :
    FreeArc (Pivot.k m) ∨ FreeArc (S m) := by
  by_cases a : ∃ c : ℝ, Pivot.k m = fun _ => c
  · right
    apply free_of_analytic (fun s => (h.analytic s).2.2.2.2)
    rintro ⟨d,b⟩
    obtain ⟨c,a⟩ := a
    have j : J m = fun _ => (c,d) := by funext s; simp only [J,S,a,b]
    obtain ⟨s,hs⟩ := orb.hasRegular
    obtain ⟨i,_,_,_,eq,nz⟩ := orb.run s hs
    have flat : deriv (state m i) s = 0 := by
      unfold state jet low
      simp only [j,deriv_const',Pi.zero_def,Function.comp_def]
    exact nz (eq.symm.trans flat)
  · exact .inl (free_of_analytic (fun s => (h.analytic s).2.1) a)

def NoFreeOrbit (model : Model) : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    let A := model m.a m.b m.lam r
    Identification m r A → Orbit m A → (FreeArc (Pivot.k m) ∨ FreeArc (S m)) → False

theorem noOrbit_of_free {model : Model} (hop : NoFreeOrbit model) : NoOrbit model := by
  intro O F p f v hd he hq m r ready sec rows A ids orb
  exact hop O F p f v hd he hq m r ready sec rows ids orb (orb.generator ready)

end QSR.Integration.Ord
