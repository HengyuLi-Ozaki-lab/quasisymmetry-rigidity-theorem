import QSR.Target

/- Semantic check only. The main theorem never imports this file.
Representatives are required to coincide only in the open domain.
In particular no values or derivatives outside its closure are fixed. -/
namespace ReviewFinal.Extensions
open QSR.Target QSR.LocalJet Matrix Set Filter
open scoped Topology ContDiff

variable {Ω : Set V} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f g : V → Y} {p p' ψ ψ' : Scalar} {B B' u u' : V → V}

structure Same (Ω : Set V) (f g : V → Y) : Prop where
  left : SmoothNear (closure Ω) f
  right : SmoothNear (closure Ω) g
  interior : EqOn f g Ω

theorem Same.flip (h : Same Ω f g) : Same Ω g f :=
  ⟨h.right,h.left,h.interior.symm⟩

theorem Same.closed (h : Same Ω f g) : EqOn f g (closure Ω) := by
  obtain ⟨_,_,sf,hf⟩ := h.left
  obtain ⟨_,_,sg,hg⟩ := h.right
  exact h.interior.of_subset_closure (hf.continuousOn.mono sf)
    (hg.continuousOn.mono sg) subset_closure (Subset.refl _)

private theorem iter_cont (h : SmoothNear (closure Ω) f) (n : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ n f) (closure Ω) := by
  obtain ⟨s,hs,ss,hf⟩ := h
  have h1 := hf.continuousOn_iteratedFDerivWithin (m := n)
    (by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)) hs.uniqueDiffOn
  exact (h1.congr (iteratedFDerivWithin_of_isOpen n hs).symm).mono ss

theorem Same.all_orders (h : Same Ω f g) (op : IsOpen Ω) (n : ℕ) :
    EqOn (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ n g) (closure Ω) := by
  have h0 : EqOn (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ n g) Ω := by
    intro x hx
    exact ((iteratedFDerivWithin_of_isOpen n op) hx).symm.trans
      ((iteratedFDerivWithin_congr h.interior hx n).trans ((iteratedFDerivWithin_of_isOpen n op) hx))
  exact h0.of_subset_closure (iter_cont h.left n) (iter_cont h.right n)
    subset_closure (Subset.refl _)

private theorem derivative (h : EqOn f g Ω) (op : IsOpen Ω) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := by
  intro x hx
  exact (h.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq

theorem Same.d (h : Same Ω f g) (op : IsOpen Ω) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) (closure Ω) := by
  obtain ⟨_,so,sf,hf⟩ := h.left
  obtain ⟨_,to',sg,hg⟩ := h.right
  exact (derivative h.interior op).of_subset_closure
    ((hf.continuousOn_fderiv_of_isOpen so (by simp)).mono sf)
    ((hg.continuousOn_fderiv_of_isOpen to' (by simp)).mono sg)
    subset_closure (Subset.refl _)

theorem Same.jets (h : Same Ω B B') (op : IsOpen Ω) :
    EqOn (fieldJet B) (fieldJet B') (closure Ω) := by
  intro x hx
  unfold fieldJet
  rw [h.d op hx]

theorem Same.gradient (h : Same Ω p p') (op : IsOpen Ω) :
    EqOn (grad p) (grad p') (closure Ω) := by
  intro x hx
  unfold grad
  rw [h.d op hx]

theorem Same.normal (h : Same Ω ψ ψ') (op : IsOpen Ω) {x : V} (hx : x ∈ Ω) (v : V) :
    NormalDefinite ψ x v ↔ NormalDefinite ψ' x v := by
  have h2 := derivative ((h.gradient op).mono subset_closure) op hx
  unfold NormalDefinite
  rw [h2]

theorem mhd (op : IsOpen Ω) (b : Same Ω B B') (q : Same Ω p p')
    (e : Equilibrium Ω B p) : Equilibrium Ω B' p' := by
  refine ⟨b.right, q.right, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← b.jets op (subset_closure hx)]
    exact e.divZero x hx
  · intro x hx
    rw [← b.jets op (subset_closure hx), ← b.interior hx, ← q.gradient op (subset_closure hx)]
    exact e.force x hx
  · intro x hx r hr
    rw [← b.closed (frontier_subset_closure hx)]
    exact e.tangent x hx r hr
  · intro x hx
    rw [← b.closed hx]
    exact e.nonzero x hx

theorem label (op : IsOpen Ω) (b : Same Ω B B') (q : Same Ω p p')
    (z : Same Ω ψ ψ') (l : Flux Ω B p ψ) : Flux Ω B' p' ψ' := by
  refine ⟨z.right, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← b.interior hx, ← z.gradient op (subset_closure hx)]
    exact l.fieldTangent x hx
  · obtain ⟨c,hc⟩ := l.boundaryConstant
    exact ⟨c,fun x hx => (z.closed (frontier_subset_closure hx)).symm.trans (hc x hx)⟩
  · obtain ⟨γ,hγ,sub,hcrit,hess⟩ := l.axis
    refine ⟨γ,hγ,sub,?_,fun t => (z.normal op (sub (mem_range_self t)) _).mp (hess t)⟩
    intro x hx
    rw [← z.gradient op hx]
    exact hcrit x hx
  · obtain ⟨P,hP⟩ := l.pressureProfile
    refine ⟨P,?_⟩
    intro x hx
    rw [← q.closed hx, ← z.closed hx]
    exact hP x hx

theorem strong (op : IsOpen Ω) (b : Same Ω B B') (q : Same Ω p p')
    (z : Same Ω ψ ψ') (w : Same Ω u u') (h : StrongQS Ω B p ψ u) : StrongQS Ω B' p' ψ' u' := by
  refine ⟨label op b q z h.flux,w.right,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hu⟩ := h.nontrivial
    exact ⟨x,hx,by rw [← w.closed hx]; exact hu⟩
  · intro x hx
    rw [← w.jets op (subset_closure hx)]
    exact h.divZero x hx
  · intro x hx
    rw [← b.interior hx, ← w.interior hx, ← z.gradient op (subset_closure hx)]
    exact h.crossEq x hx
  · intro x hx
    have dp : EqOn (fun y => u y ⬝ᵥ B y) (fun y => u' y ⬝ᵥ B' y) Ω := by
      intro y hy
      dsimp only
      rw [w.interior hy, b.interior hy]
    have eqg : grad (fun y => u y ⬝ᵥ B y) x = grad (fun y => u' y ⬝ᵥ B' y) x := by
      unfold grad
      rw [derivative dp op hx]
    rw [← b.jets op (subset_closure hx), ← w.interior hx, ← eqg]
    exact h.covectorEq x hx

theorem independent (op : IsOpen Ω) (b : Same Ω B B') (q : Same Ω p p')
    (z : Same Ω ψ ψ') (w : Same Ω u u') :
    (Equilibrium Ω B p ↔ Equilibrium Ω B' p') ∧
    (StrongQS Ω B p ψ u ↔ StrongQS Ω B' p' ψ' u') ∧ (Killing Ω u ↔ Killing Ω u') := by
  refine ⟨⟨mhd op b q, mhd op b.flip q.flip⟩,
    ⟨strong op b q z w, strong op b.flip q.flip z.flip w.flip⟩,?_⟩
  constructor
  · intro k x hx
    rw [← w.jets op hx]
    exact k x hx
  · intro k x hx
    rw [w.jets op hx]
    exact k x hx

#check @Same.all_orders
#check @independent
#print axioms Same.all_orders
#print axioms independent

end ReviewFinal.Extensions
