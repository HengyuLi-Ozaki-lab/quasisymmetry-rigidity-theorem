import Core52
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Pole-order bound for an observed real function over a chosen subring. -/
def Grade (h : Ready u m) (A : Subring K) (n : ℕ) (g : m.interval → ℝ) : Prop :=
  ∃ x : K, (realBridge h).rel g x ∧ ((X h)⁻¹)^n*x ∈ A

structure GradeSeed (h : Ready u m) (A : Subring K) (y : m.interval → Low) : Prop where
  base : ∀ x ∈ Coefficients h, x ∈ A
  time : (X h)⁻¹ ∈ A
  curv : Grade h A 0 (fun s => Lead.k (y s))
  shear : Grade h A 0 (fun s => Lead.j (y s))
  dk : Grade h A 1 (fun s => Lead.d (y s))
  dj : Grade h A 1 (fun s => Lead.e (y s))
  ddk : Grade h A 2 (fun s => Lead.i (y s))
  ddj : Grade h A 2 (fun s => Lead.f (y s))
  nz : ∀ s, Lead.k (y s) ≠ 0
  curvInv : Grade h A 0 (fun s => (Lead.k (y s))⁻¹)

variable {h : Ready u m} {A : Subring K} {y : m.interval → Low}
  {f g : m.interval → ℝ} {n i : ℕ}

theorem GradeSeed.constant (z : GradeSeed h A y) (c : ℝ) :
    Grade h A 0 (fun _ => c) := by
  refine ⟨algebraMap ℂ K (c:ℂ),(realBridge h).base c,?_⟩
  rw [pow_zero,one_mul]
  exact z.base _ ((Coefficients h).algebraMap_mem _)

theorem GradeSeed.constInv (z : GradeSeed h A y) (c : ℝ) (hc : c ≠ 0) :
    Grade h A 0 (fun _ => c⁻¹) := by
  have t := (realBridge h).div (realBridge h).one ((realBridge h).base c) (fun _ => hc)
  simp only [one_div] at t
  refine ⟨(algebraMap ℂ K (c:ℂ))⁻¹,t,?_⟩
  rw [pow_zero,one_mul]
  exact z.base _ (inv_mem ((Coefficients h).algebraMap_mem _))

namespace Grade

theorem mul (p : Grade h A n f) (q : Grade h A i g) :
    Grade h A (n+i) (fun s => f s*g s) := by
  obtain ⟨x,r,u⟩ := p
  obtain ⟨y,s,v⟩ := q
  refine ⟨_,(realBridge h).mul r s,?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact A.mul_mem u v

theorem raise (p : Grade h A n f) (ht : (X h)⁻¹ ∈ A) (i : ℕ) :
    Grade h A (n+i) f := by
  obtain ⟨x,r,u⟩ := p
  refine ⟨x,r,?_⟩
  rw [pow_add,mul_right_comm]
  exact A.mul_mem u (A.pow_mem ht i)

theorem add (p : Grade h A n f) (q : Grade h A n g) :
    Grade h A n (fun s => f s + g s) := by
  obtain ⟨x,r,u⟩ := p
  obtain ⟨y,s,v⟩ := q
  refine ⟨_,(realBridge h).add r s,?_⟩
  rw [mul_add]
  exact A.add_mem u v

theorem sub (p : Grade h A n f) (q : Grade h A n g) :
    Grade h A n (fun s => f s - g s) := by
  obtain ⟨x,r,u⟩ := p
  obtain ⟨y,s,v⟩ := q
  refine ⟨_,(realBridge h).sub r s,?_⟩
  rw [mul_sub]
  exact A.sub_mem u v

theorem neg (p : Grade h A n f) :
    Grade h A n (fun s => -f s) := by
  obtain ⟨x,r,u⟩ := p
  refine ⟨_,(realBridge h).neg r,?_⟩
  rw [mul_neg]
  exact A.neg_mem u

theorem pow (p : Grade h A n f) (d : ℕ) :
    Grade h A (n*d) (fun s => f s ^ d) := by
  induction d with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    exact ⟨_,(realBridge h).one,by rw [pow_zero,mul_one]; exact A.one_mem⟩
  | succ d ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul p

theorem div (p : Grade h A n f) (q : Grade h A 0 (fun s => (g s)⁻¹)) :
    Grade h A n (fun s => f s / g s) := by
  simpa only [div_eq_mul_inv] using p.mul q

theorem inv_mul (p : Grade h A 0 (fun s => (f s)⁻¹)) (q : Grade h A 0 (fun s => (g s)⁻¹)) :
    Grade h A 0 (fun s => (f s * g s)⁻¹) := by
  simpa only [mul_inv_rev] using q.mul p

theorem inv_pow (p : Grade h A 0 (fun s => (f s)⁻¹)) (d : ℕ) :
    Grade h A 0 (fun s => (f s ^ d)⁻¹) := by
  simpa only [← _root_.inv_pow,Nat.zero_mul] using p.pow d

end Grade
end QSR.Integration.Ord.AxisField.Lower
