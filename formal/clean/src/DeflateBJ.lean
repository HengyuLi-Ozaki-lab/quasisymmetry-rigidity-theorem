import JetBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
open Polynomial
variable {O : ValuationSubring K} {θ s : K}

theorem forward (p : Polynomial K)
    (small : ∀ n : ℕ, n ≠ 0 → Tiny134 O s (p.eval (θ+n))) :
    Tiny134 O s (p.eval θ) := by
  induction p using (measure (@Polynomial.natDegree K _)).wf.induction with
  | h p ih =>
    by_cases hp : p=0
    · rw [hp,Polynomial.eval_zero]; exact Tiny134.zero140 _ _
    let q := p.comp (Polynomial.X + Polynomial.C 1)
    have nq : q.natDegree=p.natDegree := by
      dsimp only [q];rw [natDegree_comp,natDegree_X_add_C,mul_one]
    have lq : q.leadingCoeff=p.leadingCoeff := by
      dsimp [q]
      rw [leadingCoeff_comp (by rw [natDegree_X_add_C];decide),
        leadingCoeff_X_add_C,one_pow,mul_one]
    have ne : q≠0 := leadingCoeff_ne_zero.mp (lq.symm ▸ leadingCoeff_ne_zero.mpr hp)
    have dq : p.degree=q.degree := by
      rw [degree_eq_natDegree hp,degree_eq_natDegree ne,nq]
    by_cases zero : p-q=0
    · have e := sub_eq_zero.mp zero
      have u := small 1 one_ne_zero
      have eq : q.eval θ=p.eval (θ+1) := by
        dsimp [q]; rw [eval_comp,eval_add,eval_X,eval_C]
      rw [Nat.cast_one,←eq,←e] at u
      exact u
    have le : (p-q).natDegree<p.natDegree := by
      rw [natDegree_lt_iff_degree_lt zero,←degree_eq_natDegree hp]
      exact degree_sub_lt dq hp lq.symm
    have u := ih (p-q) le
    have aux (z : K) : q.eval z=p.eval (z+1) := by
      dsimp [q];rw [eval_comp,eval_add,eval_X,eval_C]
    have v : ∀ n : ℕ, n≠0 → Tiny134 O s ((p-q).eval (θ+n)) := by
      intro n hn
      rw [eval_sub,aux,add_assoc,←Nat.cast_add_one]
      exact (small n hn).sub (small (n+1) (Nat.succ_ne_zero n))
    have e := u v
    rw [eval_sub,aux] at e
    have m := small 1 one_ne_zero
    rw [Nat.cast_one] at m
    simpa only [sub_add_cancel] using e.add m

theorem unitProbe (h : Reduces O θ 0) (n : ℕ) :
    Reduces O (θ+n) n := by simpa only [zero_add] using h.add (CubicI.num O n)

theorem deflate [CharZero (ResidueField O)] {k : ℕ} {g : K → K}
    (rt : Reduces O θ 0) (nt : θ≠0)
    (poly : ∃ p : Polynomial K, ∀ u, g u=u^k*p.eval u)
    (small : ∀ n : ℕ, n≠0 → Tiny134 O s (g (θ+n))) :
    Tiny134 O (θ^k*s) (g θ) := by
  obtain ⟨p,e⟩ := poly
  rw [e];unfold Tiny134
  rw [mul_div_mul_left _ _ (pow_ne_zero _ nt)]
  apply forward p
  intro n hn
  have v := small n hn
  rw [e] at v
  exact v.cancel ((unitProbe rt n).pow k) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn))

variable {ω : ℕ → K} {f : Form65}

theorem expand (ω : ℕ → K) (f : Form65) :
    ∃ p : Polynomial K, ∀ t, f.eval (curve ω t) =
      (jet f).base.eval ω+t*((jet f).lin.eval ω+t*((jet f).quad.eval ω+t*p.eval t)) := by
  induction f with
  | lit z =>
    refine ⟨0,?_⟩
    intro t
    change (z:K)=z+t*((0:ℤ)+t*((0:ℤ)+t*Polynomial.eval _ 0))
    simp
  | atom i =>
    refine ⟨0,?_⟩
    intro t
    change (anchorII i).eval ω+t*(variation i).eval ω=(anchorII i).eval ω+
      t*((variation i).eval ω+t*((0:ℤ)+t*Polynomial.eval _ 0))
    simp
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    refine ⟨p+q,?_⟩
    intro t
    change a.eval _+b.eval _= ((jet a).add (jet b)).base.eval ω+
      t*(((jet a).add (jet b)).lin.eval ω+t*(((jet a).add (jet b)).quad.eval ω+t*_))
    rw [hp,hq,eval_add]
    simp only [Jet.add,add_evalHW1j]
    ring
  | mul a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    let x := jet a
    let y := jet b
    let A := Polynomial.C (x.base.eval ω)
    let B := Polynomial.C (x.lin.eval ω)
    let C := Polynomial.C (x.quad.eval ω)
    let D := Polynomial.C (y.base.eval ω)
    let E := Polynomial.C (y.lin.eval ω)
    let F := Polynomial.C (y.quad.eval ω)
    let z : Polynomial K := Polynomial.X
    refine ⟨B*F+C*E+z*C*F + p*(D+z*E+z^2*F) + (A+z*B+z^2*C)*q + z^3*p*q,?_⟩
    intro t
    change a.eval _*b.eval _= ((jet a).mul (jet b)).base.eval ω+
      t*(((jet a).mul (jet b)).lin.eval ω+t*(((jet a).mul (jet b)).quad.eval ω+t*_))
    rw [hp,hq]
    simp only [z,A,B,C,D,E,F,x,y,Jet.mul,add_evalHW1j,mul_evalHW1j,
      eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring

theorem order2 (sq : ω 0^2= -1) (check : through1 f=true) :
    ∃ p : Polynomial K, ∀ t, f.eval (curve ω t)=t^2*p.eval t := by
  obtain ⟨r,h⟩ := expand ω f
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨Polynomial.C ((jet f).quad.eval ω)+Polynomial.X*r,?_⟩
  intro t
  rw [h,exact_eval sq a,exact_eval sq b,eval_add,eval_mul,eval_C,eval_X]
  ring

theorem order3 (sq : ω 0^2= -1) (check : through2 f=true) :
    ∃ p : Polynomial K, ∀ t, f.eval (curve ω t)=t^3*p.eval t := by
  obtain ⟨r,h⟩ := expand ω f
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  refine ⟨r,?_⟩
  intro t
  rw [h,exact_eval sq a,exact_eval sq b,exact_eval sq c]
  ring

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
