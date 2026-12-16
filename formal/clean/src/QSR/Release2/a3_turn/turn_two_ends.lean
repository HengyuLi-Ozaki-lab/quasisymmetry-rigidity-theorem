import QSR.Release2.a3_turn.turn_endpoint

/-! On a constant-strength face the physical normal total-pressure derivative
is either a nonzero constant, or a constant plus the divided first jet. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open Set Filter Metric
open scoped Topology

theorem two_stationary_ends {a b h : ℝ} {F v E G Q : ℝ→ℝ}
    (df : ∀ t,HasDerivAt F (h*v t) t) (dv : ∀ t,HasDerivAt v (h*E t) t)
    (left : v a=0) (right : v b=0) (distinct : F a≠F b) (ce : Continuous E) (cq : Continuous Q)
    (shape : (∃ c : ℝ,c≠0 ∧ ∀ t,G t=c) ∨ (∃ d : ℝ,∀ t,G t=d+F t)) {ε : ℝ} (ep : 0<ε) :
    ∃ t∈uIcc a b,let D := G t*E t-v t*Q t
      D≠0 ∧ |v t/D|<ε := by
  obtain ⟨E₀,eb⟩ := isCompact_uIcc.exists_bound_of_continuousOn ce.continuousOn (s:=uIcc a b)
  obtain ⟨Q₀,qb⟩ := isCompact_uIcc.exists_bound_of_continuousOn cq.continuousOn (s:=uIcc a b)
  let H := |E₀|+|Q₀|
  have hn : 0≤H := by dsimp [H];positivity
  have bound (x : ℝ) (hx : x∈uIcc a b) : |E x|≤H ∧ |Q x|≤H := by
    have e := eb x hx
    have q := qb x hx
    rw [Real.norm_eq_abs] at e q
    dsimp [H]
    exact ⟨by linarith [le_abs_self E₀,abs_nonneg Q₀],by linarith [le_abs_self Q₀,abs_nonneg E₀]⟩
  have form : (G a≠0 ∨ G b≠0) ∧ ∀ x z,|G x-G z|≤|F x-F z| := by
    rcases shape with ⟨c,nz,all⟩|⟨d,all⟩
    · exact ⟨Or.inl ((all a) ▸ nz),fun x z => by simp [all]⟩
    · constructor
      · by_contra! eq
        exact distinct (by linarith [all a,all b,eq.1,eq.2])
      · intro x z;rw [all,all]; simp
  have reg (z : ℝ) (t : ℝ) (near : |F t-F z| < |G z|/2) : |G z|/2≤|G t| := by
    have comp := form.2 t z
    have tri : |G z|≤|G t-G z|+|G t| := by
      simpa [abs_sub_comm (G z) (G t)] using (abs_sub_le (G z) (G t) 0)
    linarith only [near,tri,comp]
  rcases form.1 with az|bz
  · have ap := half_pos (abs_pos.mpr az)
    exact endpoint_small (fun t _ => df t) (fun t _ => dv t) left distinct.symm ap ap hn ep (fun _ _ => reg a _) bound
  · have bp := half_pos (abs_pos.mpr bz)
    rw [uIcc_comm a b] at bound ⊢
    exact endpoint_small (fun t _ => df t) (fun t _ => dv t) right distinct bp bp hn ep (fun _ _ => reg b _) bound

#print axioms two_stationary_ends
end QSR.FrontCramer.Turn
