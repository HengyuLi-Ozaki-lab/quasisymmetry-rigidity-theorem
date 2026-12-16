import QSR.EndpointProfile
import QSR.AxisCircle
import QSR.RotationVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Compact flux sublevels and the first possible failure of propagation for
two actual symmetry defects in the smooth physical input. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.EndpointProfile QSR.Rotation QSR.RotationVariation Set Filter Matrix
open scoped Topology ContDiff

private theorem crit_of_min {Ω : Set V} {ψ : Scalar} {x : V} (op : IsOpen Ω) (hx : x ∈ Ω)
    (extreme : IsMinOn ψ (closure Ω) x) : grad ψ x = 0 := by
  have h := (extreme.isLocalMin (mem_of_superset (op.mem_nhds hx) subset_closure)).fderiv_eq_zero
  ext i; simp [grad,h]

private theorem crit_of_max {Ω : Set V} {ψ : Scalar} {x : V} (op : IsOpen Ω) (hx : x ∈ Ω)
    (extreme : IsMaxOn ψ (closure Ω) x) : grad ψ x = 0 := by
  have h := (extreme.isLocalMax (mem_of_superset (op.mem_nhds hx) subset_closure)).fderiv_eq_zero
  ext i; simp [grad,h]

/-- The original axis and boundary are exactly the two end fibres. Every
other point lies strictly between the values and has nonzero differential. -/
theorem tokamak_flux_endpoints {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) :
    ∃ a b : ℝ, a ≠ b ∧ (∀ x ∈ closure Ω, (ψ x=a ↔ grad ψ x=0) ∧ (ψ x=b ↔ x∈frontier Ω) ∧
      ψ x ∈ uIcc a b) := by
  classical
  obtain ⟨γ,reg,ins,crit,_⟩ := hf.axis
  obtain ⟨b,bd⟩ := hf.boundaryConstant
  let a := ψ (γ 0)
  have ax (x : V) (hx : x∈closure Ω) (zero : grad ψ x=0) : ψ x=a :=
    flux_axis_value_constant hf hx (subset_closure (ins (mem_range_self 0))) zero
      ((crit _ (subset_closure (ins (mem_range_self 0)))).mpr (mem_range_self 0))
  have fr {x : V} (hx : x∈closure Ω) (no : x∉Ω) : x∈frontier Ω :=
    ⟨hx,by simpa [ho.isOpen.interior_eq] using no⟩
  have cont : ContinuousOn ψ (closure Ω) := fun x hx => (smoothAt_of_near hf.smoothFlux hx).continuousAt.continuousWithinAt
  obtain ⟨lo,hlo,minimal⟩ := ho.bounded.isCompact_closure.exists_isMinOn ho.isConnected.nonempty.closure cont
  obtain ⟨hi,hhi,maximal⟩ := ho.bounded.isCompact_closure.exists_isMaxOn ho.isConnected.nonempty.closure cont
  have vmin : ψ lo = a ∨ ψ lo = b := by
    by_cases inside : lo∈Ω
    · exact Or.inl (ax _ hlo (crit_of_min ho.isOpen inside minimal))
    exact Or.inr (bd _ (fr hlo inside))
  have vmax : ψ hi = a ∨ ψ hi = b := by
    by_cases inside : hi∈Ω
    · exact Or.inl (ax _ hhi (crit_of_max ho.isOpen inside maximal))
    exact Or.inr (bd _ (fr hhi inside))
  have between (x) (hx : x∈closure Ω) : ψ x∈uIcc a b := by
    have lower : min a b ≤ ψ lo := vmin.elim (fun h => h ▸ min_le_left a b) (fun h => h ▸ min_le_right a b)
    have upper : ψ hi ≤ max a b := vmax.elim (fun h => h ▸ le_max_left a b) (fun h => h ▸ le_max_right a b)
    exact ⟨lower.trans (minimal hx),(maximal hx).trans upper⟩
  have ne : a≠b := by
    intro eql
    have constant {x : V} (hx : x∈closure Ω) : ψ x=a := by simpa [← eql] using between x hx
    have same : Ω=range γ := Subset.antisymm (fun x hx => (crit _ (subset_closure hx)).mp
      (crit_of_min ho.isOpen hx (fun y hy => by change ψ x ≤ ψ y; rw [constant (subset_closure hx),constant hy]))) ins
    have compact : IsCompact Ω := same ▸ compact_axis_range reg
    exact compact.ne_univ ((isClopen_iff.mp ⟨compact.isClosed,ho.isOpen⟩).resolve_left ho.isConnected.nonempty.ne_empty)
  refine ⟨a,b,ne,fun x hx => ⟨⟨?_,ax x hx⟩,⟨?_,bd x⟩,between x hx⟩⟩
  · intro val
    have inside : x∈Ω := by
      by_contra no
      exact ne (val.symm.trans (bd x (fr hx no)))
    rcases le_total a b with ord|ord
    · apply crit_of_min ho.isOpen inside
      intro y hy
      have lb := (between y hy).1
      simpa [val,min_eq_left ord] using lb
    · apply crit_of_max ho.isOpen inside
      intro y hy
      have ub := (between y hy).2
      simpa [val,max_eq_left ord] using ub
  · intro val
    by_contra outside
    have inside : x∈Ω := by by_contra no; exact outside (fr hx no)
    have critical : grad ψ x=0 := by
      rcases le_total a b with ord|ord
      · apply crit_of_max ho.isOpen inside
        intro y hy
        simpa [val,max_eq_right ord] using (between y hy).2
      · apply crit_of_min ho.isOpen inside
        intro y hy
        simpa [val,min_eq_right ord] using (between y hy).1
    exact ne ((ax _ hx critical).symm.trans val)

/-- Every open neighbourhood of the full axis contains a whole small flux
subdomain including its closure. The artificial wall has a single flux value. -/
theorem tokamak_flux_core_in_axis_neighborhood {Ω U : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) (op : IsOpen U)
    (axis : ∀ x ∈ closure Ω, grad ψ x=0 → x∈U) :
    ∃ (a ρ : ℝ), 0<ρ ∧ let D := Ω ∩ {x | |ψ x-a|<ρ}
      IsOpen D ∧ (∀ x∈closure Ω, grad ψ x=0 → x∈D) ∧ closure D ⊆ Ω ∩ U ∧
      ∃ d : ℝ, ∀ x∈frontier D, ψ x=d := by
  classical
  obtain ⟨a,b,ne,ends⟩ := tokamak_flux_endpoints ho hf
  let q := fun x => |ψ x-a|
  let S := closure Ω ∩ (Ω ∩ U)ᶜ
  have compact : IsCompact S := ho.bounded.isCompact_closure.inter_right (ho.isOpen.inter op).isClosed_compl
  have cq : ContinuousOn q (closure Ω) := fun x hx =>
    ((smoothAt_of_near hf.smoothFlux hx).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  have inner {x : V} (hx : x∈closure Ω) (zero : grad ψ x=0) : x∈Ω := by
    obtain ⟨γ,_,ins,crit,_⟩ := hf.axis
    exact ins ((crit x hx).mp zero)
  have small : ∃ ρ : ℝ, 0<ρ ∧ ∀ x∈closure Ω, q x≤ρ → x∈Ω∩U := by
    by_cases has : S.Nonempty
    · obtain ⟨z,hz,minim⟩ := compact.exists_isMinOn has (cq.mono inter_subset_left)
      have zp : 0<q z := abs_pos.mpr (sub_ne_zero.mpr fun eqn => by
        have cz := ((ends z hz.1).1).mp eqn
        exact hz.2 ⟨inner hz.1 cz,axis z hz.1 cz⟩)
      refine ⟨q z/2,by positivity,fun y hy v => ?_⟩
      by_contra no
      have bound : q z ≤ q y := minim (show y∈S from ⟨hy,no⟩)
      linarith
    exact ⟨1,zero_lt_one,fun x hx _ => by by_contra no; exact has ⟨x,hx,no⟩⟩
  obtain ⟨ρ,rp,keep⟩ := small
  let D := Ω ∩ {x | q x<ρ}
  have isop : IsOpen D := (cq.mono subset_closure).isOpen_inter_preimage ho.isOpen isOpen_Iio
  have cl : closure D ⊆ closure Ω := closure_mono inter_subset_left
  have qm : MapsTo q D (Iic ρ) := fun x hx => show q x≤ρ from (show q x<ρ from hx.2).le
  have bnd : MapsTo q (closure D) (Iic ρ) := by
    simpa only [isClosed_Iic.closure_eq] using qm.closure_of_continuousOn (cq.mono cl)
  have close : closure D ⊆ Ω∩U := fun x hx => keep x (cl hx) (bnd hx)
  refine ⟨a,ρ,rp,isop,fun x hx z => ⟨inner hx z,?_⟩,close,?_⟩
  · simp [q,((ends x hx).1).mpr z,rp]
  · refine ⟨if a≤b then a+ρ else a-ρ,?_⟩
    intro x hx
    change x∈frontier D at hx
    have notD : x∉D := isop.interior_eq ▸ (show x∉interior D from hx.2)
    have eqn : |ψ x-a|=ρ := le_antisymm (bnd hx.1) (le_of_not_gt fun h => notD ⟨(close hx.1).1,h⟩)
    have interval := (ends x (cl hx.1)).2.2
    by_cases ord : a≤b
    · have low : a≤ψ x := by simpa [min_eq_left ord] using interval.1
      rw [abs_of_nonneg (sub_nonneg.mpr low)] at eqn
      rw [if_pos ord]; linarith
    · have high : ψ x≤a := by simpa [max_eq_left (le_of_not_ge ord)] using interval.2
      rw [abs_of_nonpos (sub_nonpos.mpr high)] at eqn
      rw [if_neg ord]; linarith

/-- There can be no first loss at the outer boundary. For the actual physical
flux, any failure to cover the interior by an open set containing the axis
has a first *interior regular* point, with all smaller flux bands covered. -/
theorem tokamak_first_regular_front {Ω U : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hf : Flux Ω B p ψ) (op : IsOpen U)
    (axis : ∀ x ∈ closure Ω, grad ψ x=0 → x∈U) (fails : ¬Ω⊆U) :
    ∃ (a : ℝ) (z : V), z∈Ω ∧ z∉U ∧ grad ψ z≠0 ∧ 0< |ψ z-a| ∧
      (∀ x∈closure Ω, grad ψ x=0 → ψ x=a) ∧
      (∀ x∈closure Ω, |ψ x-a|< |ψ z-a| → x∈U) := by
  classical
  obtain ⟨a,b,ne,ends⟩ := tokamak_flux_endpoints ho hf
  obtain ⟨y,hy,miss⟩ := not_subset.mp fails
  let S := closure Ω ∩ Uᶜ
  let q := fun x => |ψ x-a|
  have cy : y∈closure Ω := subset_closure hy
  have cq : ContinuousOn q (closure Ω) := fun x hx =>
    ((smoothAt_of_near hf.smoothFlux hx).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  have compact : IsCompact S := ho.bounded.isCompact_closure.inter_right op.isClosed_compl
  obtain ⟨z,hz,minim⟩ := compact.exists_isMinOn ⟨y,cy,miss⟩ (cq.mono inter_subset_left)
  have noaxis : grad ψ z≠0 := fun h => hz.2 (axis z hz.1 h)
  have nb : ψ y≠b := fun eq => ((ends y cy).2.1.mp eq).2 (ho.isOpen.interior_eq.symm ▸ hy)
  have strict : q y< |b-a| := by
    obtain ⟨l,r⟩ := (ends y cy).2.2
    by_cases ord : a≤b
    · simp only [min_eq_left ord,max_eq_right ord] at l r
      dsimp only [q]
      rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr ord)]
      linarith [lt_of_le_of_ne r nb]
    · have rev := le_of_not_ge ord
      simp only [min_eq_right rev,max_eq_left rev] at l r
      dsimp only [q]
      rw [abs_of_nonpos (sub_nonpos.mpr r),abs_of_nonpos (sub_nonpos.mpr rev)]
      linarith [lt_of_le_of_ne l (Ne.symm nb)]
  have zlow : q z< |b-a| := lt_of_le_of_lt (minim (show y∈S from ⟨cy,miss⟩)) strict
  have inside : z∈Ω := by
    by_contra no
    have boundary : z∈frontier Ω := ⟨hz.1,by simpa [ho.isOpen.interior_eq] using no⟩
    have eq : q z=|b-a| := by simp [q,(ends z hz.1).2.1.mpr boundary]
    linarith
  refine ⟨a,z,inside,hz.2,noaxis,abs_pos.mpr (sub_ne_zero.mpr (fun h => noaxis ((ends z hz.1).1.mp h))),
    fun x hx hx0 => (ends x hx).1.mpr hx0,fun x hx low => ?_⟩
  by_contra no
  exact (not_lt_of_ge (minim (show x∈S from ⟨hx,no⟩))) low

#print axioms tokamak_flux_core_in_axis_neighborhood
#print axioms tokamak_first_regular_front
#print axioms tokamak_flux_endpoints
end QSR.Target
