import DriftGq
import CodeGp
import FinalGn
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)

noncomputable def rho (m : Mark Ω B Ψ) (C : ℝ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i=2 then m.a else if i=3 then C else σ i
noncomputable def sigma (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) (σ : ℕ → ℝ)
    (s : m.interval) (i : ℕ) : ℝ :=
  if i=0 then (m.params r).k s else if i=1 then w m r s else rho m C σ i

noncomputable def three (m : Mark Ω B Ψ) (C : ℝ) (σ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i<2 then 1 else rho m C σ i

variable (σ : ℕ → ℝ)
theorem mono_eq (s : m.interval) (j : ℕ) :
    value (sigma m r C σ s) j =
    (m.params r).k s^digit j 0*(w m r s)^digit j 1*value (three m C σ) j := by
  have eq (i : ℕ) : sigma m r C σ s i ^ digit j i =
      (if i=0 then (m.params r).k s^digit j 0 else 1) *
      (if i=1 then (w m r s)^digit j 1 else 1) *
      (three m C σ i)^digit j i := by
    rcases Nat.eq_zero_or_pos i with hi|hi
    · subst i; simp [sigma,three]
    by_cases hh : i=1
    · subst i; simp [sigma,three]
    simp [sigma,three,show i≠0 by omega,hh,show ¬i<2 by omega]
  unfold value
  simp_rw [eq]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

noncomputable def den (m : Mark Ω B Ψ) (r : Remaining) (p : Data) : m.interval → ℝ :=
  fun s => (p.s:ℝ)*((m.params r).k s*m.a)^p.d
noncomputable def rawVal (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) (σ : ℕ → ℝ)
    (p : Raw) (s : m.interval) : ℝ := p.meaning (sigma m r C σ s)
noncomputable def point (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) (σ : ℕ → ℝ)
    (p : Data) := rawVal m r C σ p.p / den m r p
noncomputable def Fits (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) (σ : ℕ → ℝ)
    (x : m.interval → ℝ) (p : Data) :=
  ∀ s, Correct (sigma m r C σ s) (x s) p

theorem den_ne {p : Data} (hs : p.s≠0) (s : m.interval) : den m r p s≠0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr hs)
    (pow_ne_zero _ (mul_ne_zero (m.k_pos r s).ne' m.a_ne))

variable {σ}
theorem Fits.to_point {p : Data} {x : m.interval → ℝ}
    (h : Fits m r C σ x p) (ok : p.ok=true) : point m r C σ p=x := by
  ext s
  obtain ⟨hs,_,eq⟩ := h s ok
  apply (div_eq_iff (den_ne hs s)).mpr
  rw [rawVal,eq,den,← mul_assoc]
  rfl

theorem Fits.cap {p : Data} {x : m.interval → ℝ}
    (h : Fits m r C σ x p) (ok : p.ok=true) : p.p.cap p.b ∧ p.s≠0 :=
  let e := h ⟨0,by simpa only [Mark.interval,Set.mem_setOf_eq,mul_zero] using m.arc.origin⟩ ok
  ⟨e.2.1,e.1⟩

theorem point_fits (p : Data) (hs : p.s≠0) (hc : p.p.cap p.b) :
    Fits m r C σ (point m r C σ p) p := by
  intro s _
  refine ⟨hs,hc,?_⟩
  change rawVal m r C σ p.p s=rawVal m r C σ p.p s/den m r p s *
    (p.s:ℝ)*((m.params r).k s*m.a)^p.d
  rw [mul_assoc]
  exact (div_mul_cancel₀ _ (den_ne hs s)).symm

theorem Fits.mul {x y : m.interval → ℝ} {p q : Data} (h : Fits m r C σ x p)
    (k : Fits m r C σ y q) : Fits m r C σ (x*y) (p.mul q) := fun s => (h s).mul (k s)
theorem Fits.add {x y : m.interval → ℝ} {p q : Data} (h : Fits m r C σ x p)
    (k : Fits m r C σ y q) : Fits m r C σ (x+y) (p.plus q) := fun s => (h s).plus (k s)
theorem Fits.neg {x : m.interval → ℝ} {p : Data} (h : Fits m r C σ x p) :
    Fits m r C σ (-x) p.neg := fun s => (h s).neg
theorem Fits.sub {x y : m.interval → ℝ} {p q : Data} (h : Fits m r C σ x p)
    (k : Fits m r C σ y q) : Fits m r C σ (x-y) (p.plus q.neg) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
end QSR.Integration.LiveSx.Rings
