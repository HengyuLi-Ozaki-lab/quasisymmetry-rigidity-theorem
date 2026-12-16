import Pack132
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def fp133 (t : Form65) : ℕ → Form65 :=
  @Nat.rec (fun _ => Form65) (.lit 1) (fun _ r => .mul r t)

private theorem fpVal133 (t : Form65) (σ : ℕ → K) (n : ℕ) :
    (fp133 t n).eval σ = t.eval σ ^ n := by
  induction n with
  | zero => change ((1:ℤ):K)=_; simp
  | succ n ih =>
    change (fp133 t n).eval σ * t.eval σ = _
    rw [ih,pow_succ]

noncomputable def hd133 (j : ℕ) : ℕ := if 18 ≤ j ∧ j ≤ 25 then 1 else 0

noncomputable def pad133 (t : Form65) (n : ℕ) (p : Form65) : Form65 :=
  if n = 0 then p else .mul (fp133 t n) p

noncomputable def hom133 (t : Form65) (L : ℕ → Form65) : Form65 → ℕ × Form65 :=
  @Form65.rec (fun _ => ℕ × Form65) (fun z => (0,.lit z)) (fun j => (hd133 j,L j))
    (fun _ _ x y =>
      let n := max x.1 y.1
      (n,.add (pad133 t (n-x.1) x.2) (pad133 t (n-y.1) y.2)))
    (fun _ _ x y => (x.1+y.1,.mul x.2 y.2))

private theorem padded133 (t : Form65) (σ : ℕ → K) (p : ℕ × Form65)
    (x : K) (eq : p.2.eval σ=t.eval σ^p.1*x) (n : ℕ) (le : p.1 ≤ n) :
    (pad133 t (n-p.1) p.2).eval σ=t.eval σ^n*x := by
  unfold pad133
  split
  · have e : p.1=n := by omega
    rwa [← e]
  · change (fp133 t (n-p.1)).eval σ * p.2.eval σ=_
    rw [fpVal133,eq,← mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem hom_spec133 (t : Form65) (L : ℕ → Form65) (σ τ : ℕ → K)
    (law : ∀ j, (L j).eval σ=t.eval σ^hd133 j*τ j) (p : Form65) :
    (hom133 t L p).2.eval σ=t.eval σ^(hom133 t L p).1*p.eval τ := by
  induction p with
  | lit z => exact (show (z:K)=t.eval σ^0*(z:K) by rw [pow_zero,one_mul])
  | atom i => exact law i
  | add x y a b =>
    let h := hom133 t L
    let n := max (h x).1 (h y).1
    change (pad133 t (n-(h x).1) (h x).2).eval σ +
        (pad133 t (n-(h y).1) (h y).2).eval σ=t.eval σ^n*(x.eval τ+y.eval τ)
    rw [padded133 t σ (h x) _ a n (le_max_left _ _),
        padded133 t σ (h y) _ b n (le_max_right _ _),mul_add]
  | mul x y a b =>
    change (hom133 t L x).2.eval σ * (hom133 t L y).2.eval σ =
      t.eval σ^((hom133 t L x).1+(hom133 t L y).1)*(x.eval τ*y.eval τ)
    rw [a,b,pow_add,mul_mul_mul_comm]

noncomputable def exact133 (f : Form65) : Bool := f.code.ok && Pack.empty (imag131 f.code.p)

theorem exact_spec133 {σ : ℕ → K} (sq : σ 0 ^ 2 = -1) (f : Form65)
    (test : exact133 f = true) : f.eval σ = 0 := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 f.code.p = .nil := by
    cases h : imag131 f.code.p with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 sq f.code.p
  rw [hp,form_code131 σ f ok] at eq
  exact eq.symm

end QSR.Integration.Ord.AxisField.Lower

