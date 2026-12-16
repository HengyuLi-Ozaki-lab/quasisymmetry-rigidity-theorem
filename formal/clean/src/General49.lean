import GeneralLimit49

/-! Common center for transcendence degrees four through six. No
independence of the radial speed s is required, hence the normalized
second curvature derivative is left free. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing Filter
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000

noncomputable def fineTuple {F : Type} [Field F] [Algebra ℂ F]
    (d : Derivation ℂ F F) (k j : F) (n : ℕ) : Fin 4 → F :=
  let ε := (d k)⁻¹
  ![(k-1)/ε^n,j/ε^n,ε,d j/ε^n]

theorem fine_layer {F : Type} [Field F] [Algebra ℂ F] (d : Derivation ℂ F F)
    (k j : F) (nz : d k ≠ 0) (n : ℕ) :
    layer d k j 1 = IntermediateField.adjoin ℂ (Set.range (fineTuple d k j n)) := by
  let ε := (d k)⁻¹
  let T := IntermediateField.adjoin ℂ (Set.range (fineTuple d k j n))
  have hT (i : Fin 4) : fineTuple d k j n i ∈ T :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have ek : ε ∈ T := hT 2
  have dk : d k ∈ T := inv_inv (d k) ▸ inv_mem (show (d k)⁻¹ ∈ T from ek)
  have back {x : F} (a : x/ε^n ∈ T) : x ∈ T := by
    have mem := mul_mem a (pow_mem ek n)
    rwa [div_mul_cancel₀ _ (pow_ne_zero n (inv_ne_zero nz))] at mem
  apply le_antisymm
  · refine layer_le d k j ?_
    intro i hi
    interval_cases i
    · have kT : k ∈ T := by
        have m := add_mem (back (x:=k-1) (hT 0)) (one_mem T)
        rwa [sub_add_cancel] at m
      exact ⟨kT,back (x:=j) (hT 1)⟩
    · exact ⟨dk,back (x:=d j) (hT 3)⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have p := pair_mem d k j (show 0 ≤ 1 by decide)
    have q := pair_mem d k j (le_refl 1)
    have q' := pow_mem (inv_mem q.1) n
    fin_cases i
    · exact div_mem (sub_mem p.1 (one_mem _)) q'
    · exact div_mem p.2 q'
    · exact inv_mem q.1
    · exact div_mem q.2 q'

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure GeneralCenter (O : ValuationSubring K) : Prop where
  base : ConstantsIn O
  nonzero : δ (k h) ≠ 0
  curv : Reduces O (k h) 1
  shear : Reduces O (j h) 0
  small : Reduces O ((δ (k h))⁻¹) 0
  rate : Reduces O (δ (j h)) 0
  curv_order : ∀ n : ℕ, Reduces O ((k h-1)/((δ (k h))⁻¹)^n) 0
  shear_order : ∀ n : ℕ, Reduces O (j h/((δ (k h))⁻¹)^n) 0
  rate_order : ∀ n : ℕ, Reduces O (δ (j h)/((δ (k h))⁻¹)^n) 0

theorem general_center (free : BaseIndependent h) : ∃ O, GeneralCenter h O := by
  have nz : δ (k h) ≠ 0 := by
    have tr : Transcendental ℂ (δ (k h)) :=
      (show AlgebraicIndependent ℂ (first_tuple δ (k h) (j h)) from free).transcendental 2
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  let ε := (δ (k h))⁻¹
  have aux (n : ℕ) : ∃ O : ValuationSubring K, ConstantsIn O ∧ Reduces O ε 0 ∧
       Reduces O ((k h-1)/ε^n) 0 ∧ Reduces O (j h/ε^n) 0 ∧ Reduces O (δ (j h)/ε^n) 0 := by
    have ind : AlgebraicIndependent ℂ (fineTuple δ (k h) (j h) n) := by
      refine independent_at (n:=3) ?_
      rw [← fine_layer δ (k h) (j h) nz n]
      exact (four_first h free).ge
    obtain ⟨O,lo,at0⟩ := place_center ind (fun _ => 0)
    change ConstantsIn O at lo
    have a (i : Fin 4) : Reduces O (fineTuple δ (k h) (j h) n i) 0 := by
      rw [← map_zero (putConstant lo)]
      exact lo.shift (at0 i)
    exact ⟨O,lo,a 2,a 0,a 1,a 3⟩
  choose W c s k0 j0 dj0 using aux
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hi : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let O := Fast.limitPlace U W
  have kc := Fast.limitPlace_order U hi W (inv_ne_zero nz) s k0
  have jc := Fast.limitPlace_order U hi W (inv_ne_zero nz) s j0
  have dc := Fast.limitPlace_order U hi W (inv_ne_zero nz) s dj0
  refine ⟨O,?_,nz,?_,?_,Fast.limitPlace_reduces U W (Eventually.of_forall s),?_,kc,jc,dc⟩
  · intro x
    exact Eventually.of_forall fun n => c n x
  · simpa only [pow_zero,div_one,sub_add_cancel,zero_add] using (kc 0).add (Reduces.one O)
  · simpa only [pow_zero,div_one] using jc 0
  · simpa only [pow_zero,div_one] using dc 0

theorem measured_general (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 4 ≤ Algebra.trdeg ℂ (intrinsic h)) : ∃ O, GeneralCenter h O := by
  apply general_center
  by_contra dep
  have bad := high.trans ((dependent_iff_three h r f rows mf).mp dep)
  norm_num at bad

end QSR.Integration.Ord.AxisField
