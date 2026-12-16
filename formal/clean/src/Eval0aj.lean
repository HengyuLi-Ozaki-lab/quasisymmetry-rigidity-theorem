import Final0ai
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def literal : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => true)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false)

noncomputable def legal (keep : ℕ → Bool) : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) keep (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ a b => a && b) (fun _ y a _ => a && literal y) (fun _ _ a => a)

noncomputable def via (α : ℕ → ShearGd.Dual) : Term55 → ShearGd.Dual :=
  @Term55.rec (fun _ => ShearGd.Dual) α (fun n => Dual.lift (.lit n))
    (fun _ _ a b => a.plus b) (fun _ _ a b => a.prod b) (fun _ a => a.neg)
    (fun _ _ => Dual.lift .bad) (fun _ _ => Dual.lift .bad)
    (fun _ _ a b => a.plus b.neg)
    (fun _ y a _ => a.prod (Dual.lift (runCode y).inverse)) (fun _ n a => a.power n)

theorem legal_eval {σ τ : ℕ → K} {α : ℕ → ShearGd.Dual} {keep : ℕ → Bool}
    (nz : basis σ≠0) (sq : i^2= -1)
    (slots : ∀ j, keep j=true → Dual.Valid σ i (τ j) (α j))
    (t : Term55) (ok : legal keep t=true) : Dual.Valid σ i (pval τ t) (via α t) := by
  induction t with
  | atom j => exact slots j ok
  | lit n => exact Dual.real i (Correct.lit σ n)
  | add _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact (a u).add (b v)
  | mul _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact (a u).mul sq (b v)
  | neg _ a => exact (a ok).neg
  | inv | der => exact False.elim (Bool.false_ne_true ok)
  | sub x y a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    change Dual.Valid _ i (pval τ x-pval τ y) _
    rw [sub_eq_add_neg]
    exact (a u).add (b v).neg
  | div x y a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    change Dual.Valid _ i (pval τ x/pval τ y) _
    rw [div_eq_mul_inv]
    have r : Correct σ (pval τ y) (runCode y) := by
      cases y <;> try contradiction
      exact Correct.lit _ _
    exact (a u).mul sq (Dual.real i (r.inverse nz))
  | pow _ n a => exact (a ok).pow sq n

theorem eval_pair {σ τ : ℕ → K} {α : ℕ → ShearGd.Dual} {keep : ℕ → Bool}
    (nz : basis σ≠0) (sq : i^2= -1)
    (slots : ∀ j, keep j=true → Dual.Valid σ i (τ j) (α j))
    (x y : Term55) (hx : legal keep x=true) (hy : legal keep y=true) :
    Dual.Valid σ i (pval τ x+i*pval τ y) ((via α x).plus (via α y).rotate) :=
  (legal_eval nz sq slots x hx).add ((legal_eval nz sq slots y hy).rot sq)

theorem pval_match {σ : ℕ → K} {x : K} {t : Term55}
    (nz : basis σ≠0) (cx : Correct σ x (runCode t))
    (ok : (runCode t).ok=true) : pval σ t=x := by
  have t0 := pval_spec σ nz t ok
  have r := cx ok
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr r.1)
      (mul_right_cancel₀ (pow_ne_zero _ nz) (t0.2.2.symm.trans r.2.2))

theorem dual_clear {σ : ℕ → K} {x y : Term55} {n : ℕ} {a b : ℤ}
    (nz : basis σ≠0) (v : Dual.Valid σ i 0 (headPair x y))
    (ok : mark n a b (headPair x y).re=true)
    (ok2 : mark n a b (headPair x y).im=true) : pval σ x+i*pval σ y=0 := by
  obtain ⟨u,v,cu,cv,eq⟩ := v
  rw [pval_match nz cu (Bool.and_eq_true_iff.mp ok).1,
    pval_match nz cv (Bool.and_eq_true_iff.mp ok2).1]
  exact eq.symm

theorem dual_zero {σ : ℕ → K} {d : ShearGd.Dual} {x : K} (nz : basis σ≠0)
    (v : Dual.Valid σ i x d)
    (test : zeroCheck d.re && zeroCheck d.im) : x=0 := by
  obtain ⟨u,v,cu,cv,eq⟩ := v
  obtain ⟨re,im⟩ := Bool.and_eq_true_iff.mp test
  rw [eq,zero_spec cu nz re,zero_spec cv nz im,mul_zero,add_zero]

end QSR.Integration.Ord.AxisField.Lower.Double0aj
