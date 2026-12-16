import Assembly33

/-! Sequences of leading representatives for actual derivatives. The
derivation of a coefficient from layer zero costs no filtration weight. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

def Seq (p : ℕ) (v : F) (V : ℕ → F) : Prop :=
  ∀ n, f.Sym (p+n) (d^[n] v) (V n)

namespace Seq
variable {f} {p q : ℕ} {x y a : F} {X Y : ℕ → F}

theorem congr (hx : f.Seq p x X) (e : ∀ n, X n = Y n) : f.Seq p x Y :=
  fun n => (hx n).congr (e n)

theorem add (hx : f.Seq p x X) (hy : f.Seq p y Y) : f.Seq p (x+y) (fun n => X n+Y n) := by
  have eq (n : ℕ) : d^[n] (x+y) = d^[n] x+d^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,Derivation.map_add]
  intro n
  rw [eq]
  exact (hx n).add (hy n)

theorem sub (hx : f.Seq p x X) (hy : f.Seq p y Y) : f.Seq p (x-y) (fun n => X n-Y n) := by
  have eq (n : ℕ) : d^[n] (x-y) = d^[n] x-d^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]
  intro n
  rw [eq]
  exact (hx n).sub (hy n)

theorem neg (hx : f.Seq p x X) : f.Seq p (-x) (fun n => -X n) := by
  have eq (n : ℕ) : d^[n] (-x) = -d^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_neg]
  intro n
  rw [eq]
  exact (hx n).neg

theorem rate (hx : f.Seq p x X) : f.Seq (p+1) (d x) (fun n => X (n+1)) := by
  intro n
  rw [show p+1+n=p+(n+1) by omega,← Function.iterate_succ_apply]
  exact hx (n+1)

variable (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell))
include ds dl

theorem low (hw : f.W p x) : f.Seq p x (fun _ => 0) := by
  intro n
  apply Sym.small
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.rate ds dl

theorem transport (hx : f.Seq p x X) (e : f.W p (y-x)) : f.Seq p y X := by
  have h := (low ds dl e).add hx
  rw [sub_add_cancel] at h
  exact h.congr (fun _ => zero_add _)

theorem scale (ha : a ∈ layer d k j 0) (hx : f.Seq p x X) :
    f.Seq p (a*x) (fun n => a*X n) := by
  have a1 := layers_mono d k j (show 0 ≤ 1 by decide) ha
  have eq (n : ℕ) : f.Sym (p+n) (d^[n] (a*x)) (a*d^[n] x) := by
    induction n with
    | zero => exact Sym.refl (W.left a1 (hx 0).bound)
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' d _ x]
      exact ih.freeze ha (hx n).bound ds dl
  exact fun n => (eq n).replace (by rw [← mul_sub]; exact W.left a1 (hx n).error)

theorem div (hx : f.Seq p x X) (ha : a ∈ layer d k j 0) :
    f.Seq p (x/a) (fun n => X n/a) := by
  simpa only [div_eq_inv_mul] using scale ds dl (inv_mem ha) hx

omit ds dl in
theorem radial (f : Fiber d k j) (rs : f.W 1 (d f.s)) (rl : f.W 3 (d f.ell)) :
    f.Seq 0 f.s (fun n => if n = 0 then f.s else 0) := by
  intro n
  cases n with
  | zero => exact Sym.refl W.rad
  | succ i =>
    rw [Function.iterate_succ_apply,zero_add,add_comm i 1]
    simpa only [if_neg (show 1+i ≠ 0 by omega)] using low rs rl rs i

end Seq
end QSR.Integration.Ord.AxisField.Fiber
