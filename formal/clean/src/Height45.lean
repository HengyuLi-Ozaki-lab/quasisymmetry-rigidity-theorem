import Orbit45
import First45
import Stable45

/-! Height five for the radial field, and height six in the angular case. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F}
    {k j : F} (f : Fiber d k j)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

omit [CharZero F] in
theorem hub_height (nt : Transcendental (layer d k j 0) f.N)
    (zt : Transcendental f.hub f.z) : 3 ≤ Algebra.trdeg ℂ f.hub := by
  have kj := free_position (f.free_velocity nt zt)
  have old := degree_equal kj
  let E := IntermediateField.adjoin ℂ (Set.range ![k,j])
  have e : E ≤ layer d k j 0 := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact (pair_mem d k j (le_refl 0)).1
    · exact (pair_mem d k j (le_refl 0)).2
  obtain ⟨ke,je,ne⟩ := f.hub_le.mp (le_refl _)
  have h : layer d k j 0 ≤ f.hub := by
    apply layer_le
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact ⟨ke,je⟩
  letI : Algebra E (layer d k j 0) := (IntermediateField.inclusion e).toAlgebra
  haveI : IsScalarTower E (layer d k j 0) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have step := degree_step (e.trans h) ne (nt.of_tower_top E)
  change Algebra.trdeg ℂ E = _ at old
  rw [old] at step
  norm_num at step
  exact step

theorem outside_five {u v : F} (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (un : u ≠ 0) (rd : f.Cut 0 (d f.s - f.D1 u v*f.m)) (out : f.m ∉ f.radialField) :
    AlgebraicIndependent ℂ (first_tuple d k j) ∧ Algebra.trdeg ℂ f.radialField = 5 := by
  obtain ⟨nt,zt,rise⟩ := f.outside hu hv un rd out
  refine ⟨f.free_first nt zt,le_antisymm f.height_five ?_⟩
  have step := (add_le_add (add_le_add (f.hub_height nt zt) le_rfl) le_rfl).trans rise
  norm_num at step
  exact step

theorem height_six (h : Algebra.trdeg ℂ f.radialField = 5)
    (tr : Transcendental f.radialField f.m) :
    Algebra.trdeg ℂ (layer d k j 2) = 6 ∧ AlgebraicIndependent ℂ f.second_tuple := by
  have u := degree_step f.radial_le_second f.sm_mem.2 tr
  rw [h] at u
  norm_num at u
  refine ⟨le_antisymm f.second_le_six u,?_⟩
  apply independent_at (n:=5)
  rw [← f.second_tuple_layer]
  simpa only [Nat.cast_ofNat] using u

end QSR.Integration.Ord.AxisField.Fiber
