import FrameBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ R S : K} {a b j k m n : ℕ}
variable {u v x y : K} {p q : Raw}

noncomputable def profile (j k m : ℕ) : Prop :=
  j+k≤smallCount m + digit m 9 ∧ j+2*k≤smallCount m + 2*digit m 9
noncomputable def ample (j k m : ℕ) : Bool :=
  decide (j+k≤smallCount m + digit m 9 ∧ j+2*k≤smallCount m + 2*digit m 9)

theorem ample_iff : ample j k m=true ↔ profile j k m := by
  unfold ample profile
  exact decide_eq_true_iff

theorem Bound.power (c : Bound O σ ρ R S) {i d l : ℕ}
    (u : x/(ρ^i*R^l*(σ 9)^d)∈O)
    (h : k≤1) (a : j+k≤l+d) (b : j+2*k≤l+2*d) :
    x/(ρ^(i+2*d)*(R^j*S^k))∈O := by
  have nr := c.nr
  have ns := c.ns
  have nv := c.nv
  have np := c.at₀.nr
  by_cases hd : d=0
  · subst d
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show j+2*k≤l by omega)
    subst l
    have v := O.toSubring.mul_mem u (O.toSubring.mul_mem (O.pow_mem c.rr r) (O.pow_mem c.rs k))
    rw [mul_zero,add_zero]
    convert v using 1
    rw [pow_zero,mul_one,div_pow,←pow_mul,←mul_div_assoc,div_mul_div_comm,pow_add R,pow_add R]
    apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
      (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
    ring
  · obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le (show k≤d by omega)
    subst_vars
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show j≤l+d by omega)
    have v := O.toSubring.mul_mem u (O.toSubring.mul_mem (O.pow_mem c.vs k)
      (O.toSubring.mul_mem (O.pow_mem c.vr d) (O.pow_mem c.rr r)))
    convert v using 1
    rw [div_pow,div_pow,mul_pow,mul_pow,pow_add (σ 9),pow_add ρ,mul_add,pow_add ρ,
      ←pow_mul,←pow_mul]
    field_simp
    apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
      (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
    have w : R^l*R^d=R^j*R^r := by rw [←pow_add,hr,pow_add]
    linear_combination x*ρ^i*σ 9^k*σ 9^d*ρ^(2*k)*S^k*ρ^(2*d)*w

theorem Bound.full (c : Bound O σ ρ R S) (h : k≤1) (l : ample j k m=true) (d : n≤cost m) :
    Pack.value σ m/(ρ^n*(R^j*S^k))∈O := by
  obtain ⟨a,b⟩ := ample_iff.mp l
  have v := c.power (c.basic m) h a b
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le d
  rw [←evalBare,e,pow_add,mul_right_comm,←div_div] at v
  have t := O.toSubring.mul_mem v (O.pow_mem (as_member c.at₀.sr) r)
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ c.at₀.nr)] at t

noncomputable def rest (n j k : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ t => if (n<cost i ∧ ample j k i=true) ∨ (n≤cost i ∧ ample (j+1) k i=true)
      then t else .node i u t)

theorem Bound.skip (c : Bound O σ ρ R S) (sr : Reduces O R 0) (h : k≤1) (p : Raw) :
    Tiny134 O (ρ^n*(R^j*S^k)) (p.meaning σ-(rest n j k p).meaning σ) := by
  induction p with
  | nil => change Tiny134 O _ (0-0);rw [sub_zero];exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if (n<cost i ∧ ample j k i=true) ∨ (n≤cost i ∧ ample (j+1) k i=true)
       then rest n j k p else Raw.node i u (rest n j k p)).meaning σ)
    split
    · next q =>
      rw [Raw.mn,add_sub_assoc]
      refine Tiny134.add (Tiny134.num ?_ u) ih
      rcases q with q|q
      · have b := c.full h q.2 (show n+1 ≤ cost i from q.1)
        rw [pow_succ,mul_right_comm,←div_div] at b
        have z:=smulW1f c.at₀.sr b
        rwa [mul_div_cancel₀ _ c.at₀.nr] at z
      · have b := c.full h q.2 q.1
        rw [pow_succ,mul_right_comm (R^j),←mul_assoc  _ _ R,←div_div] at b
        have z:=smulW1f sr b
        rwa [mul_div_cancel₀ _ c.nr] at z
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub];exact ih

noncomputable def near (n j k : ℕ) (p : Form65) :=
  p.code.ok && Pack.empty (imag131 (rest n j k p.code.p))

theorem Bound.near (c : Bound O σ ρ R S) (sr : Reduces O R 0) (h : k≤1)
    {f : Form65} (e : ZeroBE.near n j k f=true) :
    Tiny134 O (ρ^n*(R^j*S^k)) (f.eval σ) := by
  obtain ⟨ok,t⟩ := Bool.and_eq_true_iff.mp e
  have z : imag131 (rest n j k f.code.p)=.nil := by
    cases i : imag131 (rest n j k f.code.p) with
    | nil => rfl
    | node => rw [i] at t;exact False.elim (Bool.false_ne_true t)
  have v := c.skip (j:=j) (n:=n) sr h f.code.p
  rw [←imag_spec131 c.at₀.sq (rest n j k f.code.p),z,form_code131 _ _ ok] at v
  change Tiny134 O _ (f.eval σ-0) at v
  rwa [sub_zero] at v

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
