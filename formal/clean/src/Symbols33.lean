import Velocity33

/-! Weighted leading expressions with explicit error bounds. A symbol of
index n represents a term of weight at most n+1 up to an error in W n. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

structure Sym (n : ℕ) (x t : F) : Prop where
  bound : f.W (n+1) x
  error : f.W n (x-t)

namespace Sym
variable {f} {x t y u a : F} {n p : ℕ}

theorem rep (h : f.Sym n x t) : f.W (n+1) t := by
  have r := h.bound.sub (h.error.up (Nat.le_succ n))
  rwa [sub_sub_cancel] at r

theorem refl (h : f.W (n+1) x) : f.Sym n x x :=
  ⟨h,by rw [sub_self]; exact W.of_mem (zero_mem _)⟩

theorem small (h : f.W n x) : f.Sym n x 0 :=
  ⟨h.up (Nat.le_succ n),by rwa [sub_zero]⟩

theorem congr (h : f.Sym n x t) (e : t = u) : f.Sym n x u := e ▸ h

theorem replace (h : f.Sym n x t) (e : f.W n (t-u)) : f.Sym n x u := by
  refine ⟨h.bound,?_⟩
  simpa only [sub_add_sub_cancel] using h.error.add e

theorem add (h : f.Sym n x t) (g : f.Sym n y u) : f.Sym n (x+y) (t+u) := by
  refine ⟨h.bound.add g.bound,?_⟩
  rw [add_sub_add_comm]
  exact h.error.add g.error

theorem sub (h : f.Sym n x t) (g : f.Sym n y u) : f.Sym n (x-y) (t-u) := by
  refine ⟨h.bound.sub g.bound,?_⟩
  rw [sub_sub_sub_comm]
  exact h.error.sub g.error

theorem neg (h : f.Sym n x t) : f.Sym n (-x) (-t) := by
  refine ⟨h.bound.neg,?_⟩
  rw [← neg_sub_neg,neg_neg,neg_neg]
  simpa only [neg_sub] using h.error.neg

theorem left (ha : a ∈ layer d k j 1) (h : f.Sym n x t) : f.Sym n (a*x) (a*t) :=
  ⟨W.left ha h.bound,by rw [← mul_sub]; exact W.left ha h.error⟩

theorem right (h : f.Sym n x t) (ha : a ∈ layer d k j 1) : f.Sym n (x*a) (t*a) :=
  ⟨h.bound.right ha,by rw [← sub_mul]; exact h.error.right ha⟩

theorem div (h : f.Sym n x t) (ha : a ∈ layer d k j 1) : f.Sym n (x/a) (t/a) :=
  ⟨h.bound.div ha,by rw [← sub_div]; exact h.error.div ha⟩

theorem mul (h : f.Sym n x t) (g : f.Sym p y u) : f.Sym (n+p+1) (x*y) (t*u) := by
  refine ⟨by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.bound.mul g.bound,?_⟩
  rw [show x*y-t*u=(x-t)*y+t*(y-u) by ring]
  exact W.add (by simpa only [Nat.add_assoc] using h.error.mul g.bound)
    (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.rep.mul g.error)

theorem rate (h : f.Sym n x t) (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) :
    f.Sym (n+1) (d x) (d t) := by
  refine ⟨h.bound.rate ds dl,?_⟩
  rw [← map_sub]
  exact h.error.rate ds dl

theorem freeze (h : f.Sym n x (a*t)) (ha : a ∈ layer d k j 0)
    (ht : f.W (n+1) t) (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) :
    f.Sym (n+1) (d x) (a*d t) := by
  apply (h.rate ds dl).replace
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left]
  exact ht.right (deriv_layer d k j ha)

theorem test (h : f.Sym n x t) (v : F) :
    f.W n (v-x) ↔ f.W n (v-t) := by
  apply f.shift_lower
  rw [sub_sub_sub_cancel_left]
  simpa only [neg_sub] using h.error.neg

end Sym
end QSR.Integration.Ord.AxisField.Fiber
