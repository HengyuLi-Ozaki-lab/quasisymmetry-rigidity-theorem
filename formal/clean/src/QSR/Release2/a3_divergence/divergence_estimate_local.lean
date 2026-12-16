import QSR.Release2.a3_divergence.divergence_estimate_core
import QSR.Release2.a3_divergence.divergence_convex

/-! Local Carleman estimates from physical ellipticity at the marked point.
The phase parameter is chosen first and the resulting constants and open
neighborhood work for all compactly supported tests and all large weights. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.ProductPhase Set Metric
open scoped Topology
open private compact_upper from QSR.Release2.front_coupling.common_phase

theorem local_divergence_estimate (A : MatrixField) (symm : Symmetric A) (S : Smooth)
    {y : V} (level : S y=0) (reg : 0<normSq (normal S y)) {c : ℝ}
    (cp : 0<c) (elliptic : ∀ v : V,c*normSq v≤principal A y v) :
    ∃ L>0,∀ lam≥L, ∃ (O : Set V) (C T : ℝ), IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ t≥T, let φ := expScale (-lam) S
        t^3*weighted t φ (square f)+t*weighted t φ (gradSq f)≤C*weighted t φ (square (DA A f)) := by
  obtain ⟨L,lp,found⟩ := local_compensated_coefficients A symm S level reg cp elliptic
  refine ⟨L,lp,?_⟩
  intro lam hl
  obtain ⟨O,M,K,op,mem,_,kn,b⟩ := found lam hl
  refine ⟨O,4+4*K,max 1 (2*(K+M^2)),op,mem,by positivity,le_max_left ..,?_⟩
  intro f cf sub t ht
  exact physical_divergence_estimate A symm _ f cf sub ((le_max_left ..).trans ht) kn
    ((le_max_right ..).trans ht) b.gradient b.mass (fun x hx => (abs_le.mp (b.zeroth x hx)).2) b.upper

theorem local_full_estimate (A : MatrixField) (symm : Symmetric A) (S : Smooth)
    {y : V} (level : S y=0) (reg : 0<normSq (normal S y)) {c : ℝ}
    (cp : 0<c) (elliptic : ∀ v : V,c*normSq v≤principal A y v) (v : VectorField) (z : Smooth) :
    ∃ L>0,∀ lam≥L, ∃ (O : Set V) (C T : ℝ), IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ t≥T, let φ := expScale (-lam) S
        t^3*weighted t φ (square f)+t*weighted t φ (gradSq f)≤C*weighted t φ (square (fullOperator A v z f)) := by
  let drift := fun j => v j-columnDrift A j
  have continuous : Continuous (coefficientSq drift z) := by
    have q := continuous_finset_sum Finset.univ (fun i (_ : i∈Finset.univ) => (drift i).regular.continuous.pow 2)
    exact q.add (z.regular.continuous.pow 2)
  obtain ⟨H,_,bound⟩ := compact_upper (isCompact_closedBall y 1) continuous
  obtain ⟨L,lp,main⟩ := local_divergence_estimate A symm S level reg cp elliptic
  refine ⟨L,lp,?_⟩
  intro lam hl
  obtain ⟨O,C,T,op,mem,Cp,Tp,estimate⟩ := main lam hl
  refine ⟨O∩ball y 1,4*C,max T (4*C*H),op.inter isOpen_ball,⟨mem,mem_ball_self zero_lt_one⟩,
    by positivity,Tp.trans (le_max_left ..),?_⟩
  intro f hf supp t ht
  have hT : T≤t := (le_max_left ..).trans ht
  exact absorb_lower_terms A v z _ f hf (Tp.trans hT) Cp.le ((le_max_right ..).trans ht)
    (fun x hx => bound x (ball_subset_closedBall (supp hx).2))
    (estimate f hf (supp.trans inter_subset_left) t hT)

#print axioms local_divergence_estimate
#print axioms local_full_estimate
end QSR.Divergence
