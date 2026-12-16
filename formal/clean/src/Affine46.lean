import Log45

/-! The first layer is generated over the hub by z. If z is algebraic,
differentiating this extension preserves the radial affine bound for
derivatives. The angular logarithmic derivative is then affine and
its derivative has only one possible quadratic coefficient in s. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open Polynomial
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 230000
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}
    {k j : F} (f : Fiber d k j)

theorem Still.inv {f : Fiber d k j} {x : F} (hx : f.Still x) : f.Still x⁻¹ := by
  refine ⟨inv_mem hx.1,?_⟩
  by_cases e : x = 0
  · rw [e,inv_zero,Derivation.map_zero]
    exact .low (.base (zero_mem _))
  rw [← one_div,deriv_div d _ _ e,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
  exact hx.2.neg.div (pow_mem hx.1 _)

theorem still_span {S : Set F} (hs : ∀ x ∈ S, f.Still x)
    {y : F} (hy : y ∈ IntermediateField.adjoin ℂ S) : f.Still y := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => f.Still x)
    hs (fun c => f.stable ((layer d k j 0).algebraMap_mem c))
    (fun _ _ _ _ h g => h.add g) (fun _ _ h => h.inv) (fun _ _ _ _ h g => h.mul g) hy

theorem hub_still {x : F} (hx : x ∈ f.hub) : f.Still x := by
  refine f.still_span ?_ hx
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact f.stable (pair_mem d _ j (le_refl 0)).1
  · exact f.stable (pair_mem d k _ (le_refl 0)).2
  · exact f.fixed_N

theorem hub_eval_correction {x : F} (hx : x ∈ layer d k j 1) (p : f.hub[X]) :
    f.Cut 0 (d (aeval x p) - aeval x (derivative p) * d x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact (f.hub_still a.2).2
  | add p q hp hq =>
    rw [map_add,Derivation.map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval x) _ X,map_mul (aeval x) (derivative _) X,
      aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert Cut.left hx ih using 1
    ring

theorem hub_algebraic_still {x : F} (hx : x ∈ layer d k j 1) (alg : IsAlgebraic f.hub x) :
    f.Still x := by
  have ev := minpoly.aeval f.hub x
  have nz := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero ev
  have top := f.hub_eval_correction hx (minpoly f.hub x)
  rw [ev,Derivation.map_zero,zero_sub] at top
  have z := top.neg.div (eval_in f.hub_first hx (derivative (minpoly f.hub x)))
  exact ⟨hx,by simpa only [neg_neg,mul_div_cancel_left₀ _ nz] using z⟩

theorem Cut.to_affine {f : Fiber d k j} {x : F} (h : f.Cut 0 x) :
    ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ x = a + b*f.s := by
  generalize hn : 0 = n at h
  symm at hn
  induction h with
  | @low n x l =>
    rw [hn] at l
    exact ⟨x,0,l.base_mem,zero_mem _,by ring⟩
  | @slope n x s =>
    rw [hn] at s
    exact ⟨0,x,zero_mem _,s.base_mem,by ring⟩
  | angle h => omega
  | add _ _ ia ib =>
    obtain ⟨a,b,ma,mb,rfl⟩ := ia hn
    obtain ⟨c,e,mc,me,rfl⟩ := ib hn
    exact ⟨a+c,b+e,add_mem ma mc,add_mem mb me,by ring⟩

variable [CharZero F]

theorem first_still (za : IsAlgebraic f.hub f.z) {x : F} (hx : x ∈ layer d k j 1) :
    f.Still x := by
  rw [f.first_eq] at hx
  refine f.still_span ?_ hx
  intro y hy
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact f.stable (pair_mem d _ j (le_refl 0)).1
  · exact f.stable (pair_mem d k _ (le_refl 0)).2
  · exact f.fixed_N
  · exact f.hub_algebraic_still f.Nz_mem.2 za

theorem affine_motion (za : IsAlgebraic f.hub f.z) (ds : f.W 1 (d f.s)) :
    (∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ f.m = a + b*f.s) ∧
    (∃ c : F, c ∈ layer d k j 1 ∧ f.W 1 (f.ell - c*f.s^2)) := by
  have am : f.Cut 0 f.m := (f.first_still za f.Nz_mem.2).2.div f.Nz_mem.2
  refine ⟨am.to_affine,?_⟩
  obtain ⟨a,b,ma,mb,ab⟩ := am.to_affine
  obtain ⟨b₀,c,mb₀,mc,bc⟩ := (f.first_still za mb).2.to_affine
  refine ⟨c,mc,?_⟩
  rw [ell,ab,Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,bc]
  convert (((f.first_still za ma).2.bound.add (W.left mb ds)).add (W.left mb₀ W.rad)) using 1
  ring

end QSR.Integration.Ord.AxisField.Fiber
