import TapeBB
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

noncomputable def large (j : ℕ) : ℕ :=
  if j=10 ∨ j=11 ∨ j=12 ∨ j=15 ∨ j=16 ∨ j=17 then 1 else 0
noncomputable def markV (j : ℕ) : ℕ := if j=9 then 1 else 0
noncomputable def bare (j : ℕ) : ℕ := if j=9 then 0 else wt j
noncomputable def smallCount (m : ℕ) : ℕ :=
  digit m 10+digit m 11+digit m 12+digit m 15+digit m 16+digit m 17
noncomputable def hidden (k m : ℕ) : Prop :=
  k ≤ digit m 9 ∧ 3+k ≤ smallCount m + digit m 9 ∧ 4+2*k ≤ smallCount m + 2*digit m 9
noncomputable def dark (k m : ℕ) : Bool :=
  decide (k ≤ digit m 9 ∧ 3+k ≤ smallCount m + digit m 9 ∧ 4+2*k ≤ smallCount m + 2*digit m 9)
theorem dark_iff : dark k m=true ↔ hidden k m := by
  unfold dark hidden
  exact decide_eq_true_iff

structure Bound (O : ValuationSubring K) (σ : ℕ → K) (ρ R S : K) : Prop where
  at₀ : At O σ ρ
  nr : R≠0
  ns : S≠0
  nv : σ 9≠0
  rr : R∈O
  rs : R^2/S∈O
  vr : σ 9/(ρ^2*R)∈O
  vs : σ 9/(ρ^2*S)∈O
  memo : ∀ j, j<36 → σ j/(ρ^bare j*R^large j*(σ 9)^markV j)∈O

theorem evalBare (m : ℕ) : cost m=cost63 bare m 36 + 2*digit m 9 := by
  change cost m=0+bare 0*digit m 0+bare 1*digit m 1+bare 2*digit m 2+bare 3*digit m 3+bare 4*digit m 4+bare 5*digit m 5+bare 6*digit m 6+bare 7*digit m 7+bare 8*digit m 8+bare 9*digit m 9+bare 10*digit m 10+bare 11*digit m 11+bare 12*digit m 12+bare 13*digit m 13+bare 14*digit m 14+bare 15*digit m 15+bare 16*digit m 16+bare 17*digit m 17+bare 18*digit m 18+bare 19*digit m 19+bare 20*digit m 20+bare 21*digit m 21+bare 22*digit m 22+bare 23*digit m 23+bare 24*digit m 24+bare 25*digit m 25+bare 26*digit m 26+bare 27*digit m 27+bare 28*digit m 28+bare 29*digit m 29+bare 30*digit m 30+bare 31*digit m 31+bare 32*digit m 32+bare 33*digit m 33+bare 34*digit m 34+bare 35*digit m 35+2*digit m 9
  simp [smallCount,cost,wt,bare,large,markV]
  omega
theorem evalMark (m : ℕ) : cost63 markV m 36=digit m 9 := by
  change 0+markV 0*digit m 0+markV 1*digit m 1+markV 2*digit m 2+markV 3*digit m 3+markV 4*digit m 4+markV 5*digit m 5+markV 6*digit m 6+markV 7*digit m 7+markV 8*digit m 8+markV 9*digit m 9+markV 10*digit m 10+markV 11*digit m 11+markV 12*digit m 12+markV 13*digit m 13+markV 14*digit m 14+markV 15*digit m 15+markV 16*digit m 16+markV 17*digit m 17+markV 18*digit m 18+markV 19*digit m 19+markV 20*digit m 20+markV 21*digit m 21+markV 22*digit m 22+markV 23*digit m 23+markV 24*digit m 24+markV 25*digit m 25+markV 26*digit m 26+markV 27*digit m 27+markV 28*digit m 28+markV 29*digit m 29+markV 30*digit m 30+markV 31*digit m 31+markV 32*digit m 32+markV 33*digit m 33+markV 34*digit m 34+markV 35*digit m 35=digit m 9
  simp [smallCount,cost,wt,bare,large,markV]
theorem evalCount (m : ℕ) : cost63 large m 36=smallCount m := by
  change 0+large 0*digit m 0+large 1*digit m 1+large 2*digit m 2+large 3*digit m 3+large 4*digit m 4+large 5*digit m 5+large 6*digit m 6+large 7*digit m 7+large 8*digit m 8+large 9*digit m 9+large 10*digit m 10+large 11*digit m 11+large 12*digit m 12+large 13*digit m 13+large 14*digit m 14+large 15*digit m 15+large 16*digit m 16+large 17*digit m 17+large 18*digit m 18+large 19*digit m 19+large 20*digit m 20+large 21*digit m 21+large 22*digit m 22+large 23*digit m 23+large 24*digit m 24+large 25*digit m 25+large 26*digit m 26+large 27*digit m 27+large 28*digit m 28+large 29*digit m 29+large 30*digit m 30+large 31*digit m 31+large 32*digit m 32+large 33*digit m 33+large 34*digit m 34+large 35*digit m 35=smallCount m
  simp [smallCount,cost,wt,bare,large,markV]

theorem Bound.basic (c : Bound O σ ρ R S) (m : ℕ) :
    Pack.value σ m/(ρ^cost63 bare m 36*R^smallCount m*(σ 9)^digit m 9)∈O := by
  have u : ∏ j ∈ Finset.range 36, (σ j/(ρ^bare j*R^large j*(σ 9)^markV j))^digit m j∈O :=
    O.prod_mem (fun j hj => O.pow_mem (c.memo j (Finset.mem_range.mp hj)) _)
  simp only [div_pow,mul_pow,←pow_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at u
  rw [←cost_sumx,←cost_sumx,←cost_sumx,evalCount,evalMark] at u
  exact u

theorem Bound.unit (c : Bound O σ ρ R S) {i j d k : ℕ}
    (u : x/(ρ^i*R^j*(σ 9)^d)∈O)
    (l : k ≤ d) (a : 3+k≤j+d) (b : 4+2*k≤j+2*d) :
    x/((σ 9)^k*(ρ^(i+2*(d-k))*(R^2*S)))∈O := by
  have nr := c.nr
  have ns := c.ns
  have nv := c.nv
  have np := c.at₀.nr
  by_cases h : k=d
  · subst d
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    have v := O.toSubring.mul_mem u (O.toSubring.mul_mem (O.pow_mem c.rr j) c.rs)
    rw [Nat.sub_self,mul_zero,add_zero]
    convert v using 1
    rw [pow_add,←mul_div_assoc,div_mul_div_comm]
    apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
      (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
    ring
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1≤d by omega)
    subst_vars
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2≤j+d by omega)
    have v := O.toSubring.mul_mem u (O.toSubring.mul_mem c.vs
      (O.toSubring.mul_mem (O.pow_mem c.vr d) (O.pow_mem c.rr r)))
    rw [show k+1+d-k=1+d by omega]
    convert v using 1
    rw [div_pow,mul_pow,pow_add (σ 9),pow_add (σ 9),pow_add ρ,mul_add,pow_add ρ,
      ←pow_mul,mul_one]
    field_simp
    apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
      (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
    have w : R^j*R^d=R^2*R^r := by rw [←pow_add,hr,pow_add]
    linear_combination x*ρ^i*σ 9^k*σ 9*σ 9^d*ρ^2*S*ρ^(2*d)*w

theorem Bound.light (c : Bound O σ ρ R S) (h : dark 0 m=true) :
    Pack.value σ m/(ρ^cost m*(R^2*S))∈O := by
  obtain ⟨a,b,d⟩ := dark_iff.mp h
  have v := c.unit (c.basic m) a b d
  rwa [pow_zero,one_mul,Nat.sub_zero,←evalBare] at v

theorem Bound.heavy (c : Bound O σ ρ R S) (h : dark k m=true) (l : n+2*k<cost m) :
    Tiny134 O ((σ 9)^k*(ρ^n*(R^2*S))) (Pack.value σ m) := by
  obtain ⟨a,b,d⟩ := dark_iff.mp h
  have v := c.unit (c.basic m) a b d
  rw [evalBare] at l
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le
    (show n+1≤cost63 bare m 36+2*(digit m 9-k) by omega)
  rw [eq,pow_add,pow_succ,show (σ 9)^k*(ρ^n*ρ*ρ^t*(R^2*S))=
    (σ 9)^k*(ρ^n*(R^2*S))*(ρ*ρ^t) by ring,←div_div] at v
  have p := O.toSubring.mul_mem v (O.pow_mem (as_member c.at₀.sr) t)
  rw [←div_div,div_mul_cancel₀ _ (pow_ne_zero _ c.at₀.nr)] at p
  have s := smulW1f c.at₀.sr p
  rwa [mul_div_cancel₀ _ c.at₀.nr] at s

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
