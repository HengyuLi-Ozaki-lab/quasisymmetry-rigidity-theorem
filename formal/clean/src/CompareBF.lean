import NearBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF

variable {O : ValuationSubring K} {θ ρ C : K} {σ τ : ℕ → K}
variable {k d n : ℕ} {ψ : ℕ → ℕ}

theorem Window.discard (c : Window O σ τ C ρ θ)
    (bound : ∀ m : ℕ, 2*n < cost63 ψ m 36 → d < cost63 wt m 36)
    (k : ℕ) (p : Raw) :
    Tiny134 O (θ*(C^k*ρ^d))
      ((p.meaning σ-(keep ψ 9 k n p).meaning σ)-(p.meaning τ-(keep ψ 9 k n p).meaning τ)) := by
  induction p with
  | nil => change Tiny134 O _ ((0-0)-(0-0));rw [sub_self];exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O _
      (((Raw.node i u p).meaning σ - (if mask ψ 9 k n i then keep ψ 9 k n p else Raw.node i u (keep ψ 9 k n p)).meaning σ) -
       ((Raw.node i u p).meaning τ - (if mask ψ 9 k n i then keep ψ 9 k n p else Raw.node i u (keep ψ 9 k n p)).meaning τ))
    split
    · next drop =>
      obtain ⟨h1,h2⟩ := of_decide_eq_true drop
      rw [point_cost] at h1
      have j := c.excess (show k ≤ cost63 point i 36 by omega) (bound i h2)
      rw [Raw.mn,Raw.mn]
      convert (j.num u).add ih using 1
      ring
    · simp only [Raw.mn,add_sub_add_left_eq_sub];exact ih

theorem Window.apply (c : Window O σ τ C ρ θ)
    (bound : ∀ m : ℕ, 2*n < cost63 ψ m 36 → d < cost63 wt m 36)
    {p : Form65} (test : check ψ 9 k n p=true) :
    Tiny134 O (θ*(C^k*ρ^d)) (p.eval σ-p.eval τ) := by
  obtain ⟨ok,hp⟩ := Bool.and_eq_true_iff.mp test
  have z : imag131 (keep ψ 9 k n p.code.p)=.nil := by
    cases h : imag131 (keep ψ 9 k n p.code.p) with
    | nil => rfl
    | node => rw [h] at hp;exact False.elim (Bool.false_ne_true hp)
  have u := imag_spec131 c.sq (keep ψ 9 k n p.code.p)
  have v := imag_spec131 c.sq' (keep ψ 9 k n p.code.p)
  rw [z] at u v
  have out := c.discard bound k p.code.p
  rw [←u,←v,form_code131 σ p ok,form_code131 τ p ok] at out
  change Tiny134 O _ ((p.eval σ-0)-(p.eval τ-0)) at out
  rwa [sub_zero,sub_zero] at out

theorem Window.compare (c : Window O σ τ C ρ θ) {p : Form65}
    (test : check wt 9 k n p=true) :
    Tiny134 O (θ*(C^k*ρ^(2*n))) (p.eval σ-p.eval τ) :=
  c.apply (fun _ t => t) test

theorem Window.graded (c : Window O σ τ C ρ θ) {p : Form65}
    (test : check dblBB 9 k n p=true) :
    Tiny134 O (θ*(C^k*ρ^n)) (p.eval σ-p.eval τ) := by
  refine c.apply ?_ test
  intro m t
  have e : cost63 dblBB m 36=2*cost63 wt m 36 := by
    rw [cost_sumx,cost_sumx,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  rw [e] at t
  omega

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
