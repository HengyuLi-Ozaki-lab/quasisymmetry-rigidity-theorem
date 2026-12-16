import DCScale
/-! No smoothing or ellipticity premise. The phase is selected on a
neighborhood of a compact regular zero set by the scalar phase theorem. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1400000

def div (u : Triple) := total (fun i => D i (u i))
def rhs (u : Triple) (j i : Idx) :=
  if i=j then div u else D i (u j) - D j (u i)

def variation (u : Triple) (j : Idx) : Triple := fun i => D i (u j)
def fieldMass (t : ℝ) (p : Smooth) (u : Triple) := ∑ j, sumMass t p (variation u j)
def forces (t : ℝ) (p : Smooth) (u : Triple) := ∑ j, sumMass t p (rhs u j)

theorem div_form (u : Triple) (j : Idx) : Poisson (u j) (rhs u j) := by
  intro x
  fin_cases j <;>
    simp [lap,div,rhs,total,Fin.sum_univ_three,D_add,D_sub,add_val,D_comm 0 1,D_comm 0 2,D_comm 1 2] <;> ring

theorem small_rhs {K : Set V} {u : Triple} (sm : ∀ i, Small K (u i)) (j i : Idx) :
    Small K (rhs u j i) := by
  unfold rhs
  split
  · exact (((sm 0).diff 0).add ((sm 1).diff 1)).add ((sm 2).diff 2)
  · exact ((sm j).diff i).sub ((sm i).diff j)

def FieldBound (p : Smooth) (K : Set V) (C T : ℝ) : Prop :=
  ∀ (u : Triple), (∀ i, Small K (u i)) → ∀ t ≥ T,
    t*sumMass t p u ≤ C*forces t p u ∧ fieldMass t p u ≤ t*C*forces t p u

theorem DivergenceBound.field {K : Set V} {p : Smooth} {C T : ℝ}
    (h : DivergenceBound p K C T) : FieldBound p K C T := by
  intro u sm t ht
  have q (j : Idx) := h (u j) _ (sm j) (small_rhs sm j) (div_form u j) t ht
  constructor
  · unfold forces
    rw [sumMass,Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (q j).1
  · unfold forces fieldMass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (q j).2

theorem mass_lap {p : Smooth} {O : Set V} {C T : ℝ} (ht : 1 ≤ T)
    (hyp : ∀ (f : Smooth), CS f → tsupport f.value⊆O → ∀ t≥T,
        t^3*weighted t p (square f)+t*weighted t p (gradSq f)+t⁻¹*weighted t p (hessSq f)≤
          C*weighted t p (square (lap f))) :
    LaplaceBound p O C T := by
  intro f hf sm t big
  have tp : 0 < t := by linarith
  have g : 0 ≤ weighted t p (gradSq f) := by
    apply integral_nonneg
    intro x
    simp only [square,mul_val,gradSq,gradProd,total_val]
    exact mul_nonneg (mul_self_nonneg _) (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
  have d : 0 ≤ weighted t p (hessSq f) := by
    apply integral_nonneg
    intro x
    simp only [square,mul_val,hessSq,total_val]
    exact mul_nonneg (mul_self_nonneg _) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg _))
  unfold mass
  linarith only [hyp f hf sm t big, mul_nonneg tp.le g,mul_nonneg (inv_nonneg.mpr tp.le) d]

theorem field_phase (s : Smooth) {Z : Set V} (nz : Z.Nonempty) (k : IsCompact Z)
    (zero : ∀ x ∈ Z, s x=0) (reg : ∀ x ∈ Z, 0<gradSq s x) :
    ∃ (l T : ℝ) (O : Set V), 0<l ∧ 1≤T ∧ IsOpen O ∧ Z ⊆ O ∧
      ∀ K : Set V, IsCompact K → K ⊆ O →
        ∃ A : ℝ, 0<A ∧ FieldBound (expScale (-l) s) K A T := by
  obtain ⟨l,O,C,T,h,op,inc,hc,ht,_,bound⟩ := common_physical_phase s nz k zero reg
  refine ⟨l,max 1 T,O,h,le_max_left _ _,op,inc,?_⟩
  intro K hk sub
  obtain ⟨A,hp,d⟩ := divergence_of_laplace (mass_lap ht bound) hc hk op sub
  exact ⟨A,hp,d.field⟩

end QSR.DC
