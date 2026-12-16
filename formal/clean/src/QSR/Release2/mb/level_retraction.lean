import QSR.Release2.mb.level_step
import QSR.Release2.mb.level_connectivity
import Mathlib.Topology.Connected.LocPathConnected

noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Metric Filter Function
open scoped ContDiff Topology

/-- A finite composition of exact local normal corrections retracts each
compact physical regular band onto any intermediate flux value. -/
theorem regular_flux_compact_band_retraction {Ω : Set V} {B : Field} {p ψ : Scalar}
    {l h c : ℝ} (ho : Domain Ω) (hf : Flux Ω B p ψ) (hc : c∈Icc l h)
    (inside : ∀ x ∈ closure Ω, ψ x∈Icc l h → x∈Ω ∧ grad ψ x≠0) :
    let K := {x ∈ closure Ω | ψ x∈Icc l h}
    ∃ R : V → V, ContinuousOn R K ∧ (∀ x∈K, R x∈Ω ∧ ψ (R x)=c) ∧
      ∀ x∈K, ψ x=c → R x=x := by
  let K := {x ∈ closure Ω | ψ x∈Icc l h}
  let m := closure Ω
  let f := m.restrict ψ
  have cf : Continuous f := continuousOn_iff_continuous_restrict.mp
    (fun y hy => (smoothAt_of_near hf.smoothFlux hy).continuousAt.continuousWithinAt)
  letI : CompactSpace m := isCompact_iff_compactSpace.mp ho.bounded.isCompact_closure
  have compact : IsCompact K := by
    have cpt := (isClosed_Icc (a:=l) (b:=h)).preimage cf |>.isCompact.image (continuous_subtype_val (p:=fun y => y∈m))
    have image : Subtype.val '' (f ⁻¹' Icc l h)=K := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩
      · rintro ⟨hx, val⟩; exact ⟨⟨x,hx⟩,val,rfl⟩
    exact image ▸ cpt
  have reg {x : V} (m : x∈K) := inside x m.1 m.2
  obtain ⟨δ,pos,step,at0,one⟩ := regular_flux_compact_step ho hf compact (fun _ m => (reg m).1) (fun _ m => (reg m).2)
  obtain ⟨N,large⟩ := exists_nat_gt (max 0 ((h-l)/δ))
  have npos : 0 < (N:ℝ) := (le_max_left _ _).trans_lt large
  have bound : h-l<δ*(N:ℝ) := by
    have ineq := (le_max_right _ _).trans_lt large
    exact (mul_comm (N:ℝ) δ) ▸ (div_lt_iff₀ pos).mp ineq
  let d := fun x => (c-ψ x)/(N:ℝ)
  have dc : ContinuousOn d K := (continuousOn_const.sub (fun x hx =>
    (smoothAt_of_near hf.smoothFlux hx.1).continuousAt.continuousWithinAt)).div_const _
  have small {x : V} (mx : x∈K) : |d x|<δ := by
    rw [abs_lt]
    change -δ < (c-ψ x)/(N:ℝ) ∧ (c-ψ x)/(N:ℝ)<δ
    rw [lt_div_iff₀ npos,div_lt_iff₀ npos]
    have a := mx.2.1; have b := mx.2.2
    have e := hc.1; have k := hc.2
    constructor <;> linarith
  have total (x : V) : (N:ℝ)*d x = c-ψ x := by
    dsimp [d]; field_simp
  have between {x : V} (mx : x∈K) {j : ℕ} (leN : j≤N) : ψ x + (j:ℝ)*d x∈Icc l h := by
    have a := mx.2.1; have b := mx.2.2
    have e := hc.1; have k := hc.2
    have non : (0:ℝ)≤j := Nat.cast_nonneg _
    have jN : (j:ℝ)≤N := by exact_mod_cast leN
    rcases le_total 0 (d x) with z|z
    · have mn := mul_nonneg non z
      have mx' := mul_le_mul_of_nonneg_right jN z
      constructor <;> linarith only [total x,a,b,e,k,mn,mx']
    · have mn := mul_nonpos_of_nonneg_of_nonpos non z
      have mx' := mul_le_mul_of_nonpos_right jN z
      constructor <;> linarith only [total x,a,b,e,k,mn,mx']
  let F (j : ℕ) (x : V) := (fun y => step (d x,y))^[j] x
  have go (j : ℕ) (hj : j≤N) : ContinuousOn (F j) K ∧ ∀ x∈K,
      F j x∈K ∧ ψ (F j x)=ψ x+(j:ℝ)*d x ∧ (ψ x=c → F j x=x) := by
    induction j with
    | zero => simpa [F] using (show ContinuousOn id K ∧ ∀ x∈K, x∈K ∧ ψ x=ψ x ∧ (ψ x=c → x=x)
        from ⟨continuousOn_id,fun x hx => ⟨hx,rfl,fun _ => rfl⟩⟩)
    | succ j ih =>
      obtain ⟨prev,values⟩ := ih (Nat.le_of_succ_le hj)
      have nxt (x) : F (j+1) x=step (d x,F j x) := iterate_succ_apply' _ _ _
      refine ⟨fun x hx => ?_,fun x hx => ?_⟩
      · have cv := (one _ (values x hx).1 _ (small hx)).1
        have feq : F (j+1)=fun t => step (d t,F j t) := funext nxt
        rw [feq]
        exact ContinuousAt.comp_continuousWithinAt (f := fun t => (d t,F j t)) cv ((dc x hx).prodMk (prev x hx))
      · obtain ⟨m,px,fix⟩ := values x hx
        obtain ⟨_,inΩ,val⟩ := one _ m _ (small hx)
        have value : ψ (F (j+1) x)=ψ x+((j+1:ℕ):ℝ)*d x := by
          rw [nxt,val,px,Nat.cast_add,Nat.cast_one]; ring
        refine ⟨⟨subset_closure (nxt x ▸ inΩ),value ▸ between hx hj⟩,value,?_⟩
        intro eq
        rw [nxt,fix eq,show d x=0 by simp [d,eq],at0 x hx]
  obtain ⟨cn,values⟩ := go N le_rfl
  refine ⟨F N,cn,fun x hx => ?_,fun x hx => (values x hx).2.2⟩
  exact ⟨(reg (values x hx).1).1,by rw [(values x hx).2.1,total]; ring⟩

#print axioms regular_flux_compact_band_retraction
end QSR.Target
