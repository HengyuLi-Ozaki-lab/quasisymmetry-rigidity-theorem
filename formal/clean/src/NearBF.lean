import TruncBB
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

variable {O : ValuationSubring K} {θ ρ C x y u v : K} {σ τ : ℕ → K}

/-- Two bounded field elements whose difference is O(θ). -/
structure Near (O : ValuationSubring K) (θ x y : K) : Prop where
  left : x∈O
  right : y∈O
  diff : (x-y)/θ∈O

theorem Near.same (i : x∈O) : Near O θ x x := by
  refine ⟨i,i,?_⟩
  rw [sub_self,zero_div]
  exact O.zero_mem

theorem Near.mul (i : Near O θ x y) (j : Near O θ u v) : Near O θ (x*u) (y*v) := by
  refine ⟨O.toSubring.mul_mem i.left j.left,O.toSubring.mul_mem i.right j.right,?_⟩
  have a := O.toSubring.mul_mem i.diff j.left
  have b := O.toSubring.mul_mem i.right j.diff
  rw [show x*u-y*v=(x-y)*u+y*(u-v) by ring,add_div,←div_mul_eq_mul_div,mul_div_assoc]
  exact O.toSubring.add_mem a b

theorem Near.pow (i : Near O θ x y) (n : ℕ) : Near O θ (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Near.same O.one_mem
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul i

theorem Near.prod (s : Finset ℕ) (u v : ℕ → K) (a : ∀ j∈s, Near O θ (u j) (v j)) :
    Near O θ (∏ j∈s, u j) (∏ j∈s, v j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact Near.same O.one_mem
  | @insert j s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact (a j (Finset.mem_insert_self _ _)).mul (ih (fun i hi => a i (Finset.mem_insert_of_mem hi)))

noncomputable def point (j : ℕ) : ℕ := if j=9 then 1 else 0

theorem point_cost (m : ℕ) : cost63 (mark 9) m 36=2*cost63 point m 36 := by
  rw [cost_sumx,cost_sumx,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold mark point
  split_ifs <;> simp

structure Window (O : ValuationSubring K) (σ τ : ℕ → K) (C ρ θ : K) : Prop where
  nr : ρ≠0
  sr : Reduces O ρ 0
  nc : C≠0
  ic : C∈O
  sq : σ 0^2= -1
  sq' : τ 0^2= -1
  val : ∀ j, j<36 → Near O θ (σ j/(C^point j*ρ^wt j)) (τ j/(C^point j*ρ^wt j))

theorem Window.mono (c : Window O σ τ C ρ θ) (m : ℕ) :
    Near O θ (Pack.value σ m/(C^cost63 point m 36*ρ^cost63 wt m 36))
      (Pack.value τ m/(C^cost63 point m 36*ρ^cost63 wt m 36)) := by
  have f := Near.prod (Finset.range 36)
    (fun j => (σ j/(C^point j*ρ^wt j))^digit m j)
    (fun j => (τ j/(C^point j*ρ^wt j))^digit m j)
    (fun j hj => (c.val j (Finset.mem_range.mp hj)).pow _)
  simp only [div_pow,mul_pow,←pow_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,←cost_sumx] at f
  exact f

theorem Window.excess (c : Window O σ τ C ρ θ) {k d m : ℕ}
    (hm : k ≤ cost63 point m 36) (hw : d < cost63 wt m 36) :
    Tiny134 O (θ*(C^k*ρ^d)) (Pack.value σ m-Pack.value τ m) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ cost63 wt m 36 from hw)
  have z := (c.mono m).diff
  rw [←sub_div,div_right_comm,hl,hj,pow_add,pow_add ρ,mul_mul_mul_comm,←div_div] at z
  have a := O.toSubring.mul_mem z (O.toSubring.mul_mem (O.pow_mem c.ic l)
    (O.pow_mem (as_member c.sr) j))
  rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ c.nc) (pow_ne_zero _ c.nr)),
    pow_succ,←mul_assoc,←div_div] at a
  have t := smulW1f c.sr a
  rw [mul_div_cancel₀ _ c.nr,div_div] at t
  exact t

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
