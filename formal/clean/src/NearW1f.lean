import CalcW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z w : K}
theorem smulW1f (p : Reduces O x 0) (q : y ∈ O) : Reduces O (x*y) 0 := by
  have a := p.mul (Reduces.self (⟨_,q⟩:O))
  rwa [zero_mul] at a
theorem ssubW1f (p : Reduces O x 0) (q : Reduces O y 0) : Reduces O (x-y) 0 := by
  simpa only [sub_eq_add_neg,neg_zero,add_zero] using p.add q.neg
theorem saddW1f (p : Reduces O x 0) (q : Reduces O y 0) : Reduces O (x+y) 0 := by
  simpa only [zero_add] using p.add q

structure NearW1f (O : ValuationSubring K) (x y : K) : Prop where
  l : x ∈ O
  r : y ∈ O
  d : Reduces O (x-y) 0

namespace NearW1f
theorem same (p : x ∈ O) : NearW1f O x x :=
  ⟨p,p,by rw [sub_self]; exact Reduces.zero O⟩
theorem mul (p : NearW1f O x y) (q : NearW1f O z w) : NearW1f O (x*z) (y*w) :=
  ⟨O.toSubring.mul_mem p.l q.l,O.toSubring.mul_mem p.r q.r,by
    rw [show x*z-y*w=(x-y)*z+(z-w)*y by ring]
    exact saddW1f (smulW1f p.d q.l) (smulW1f q.d p.r)⟩
theorem add (p : NearW1f O x y) (q : NearW1f O z w) : NearW1f O (x+z) (y+w) :=
  ⟨O.toSubring.add_mem p.l q.l,O.toSubring.add_mem p.r q.r,by
    rw [show x+z-(y+w)=(x-y)+(z-w) by ring]
    exact saddW1f p.d q.d⟩
theorem sub (p : NearW1f O x y) (q : NearW1f O z w) : NearW1f O (x-z) (y-w) :=
  ⟨O.toSubring.sub_mem p.l q.l,O.toSubring.sub_mem p.r q.r,by
    rw [show x-z-(y-w)=(x-y)-(z-w) by ring]
    exact ssubW1f p.d q.d⟩
theorem neg (p : NearW1f O x y) : NearW1f O (-x) (-y) := by
  simpa only [zero_sub] using (same O.zero_mem).sub p
theorem pow (p : NearW1f O x y) (n : ℕ) : NearW1f O (x^n) (y^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact same O.one_mem
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul p
theorem div (p : NearW1f O x y) (q : z⁻¹ ∈ O) : NearW1f O (x/z) (y/z) := by
  simpa only [div_eq_mul_inv] using p.mul (same q)
end NearW1f

theorem sqsmallW1f (m : x ∈ O) (p : Reduces O (x^2) 0) : Reduces O x 0 := by
  have r := Reduces.self (⟨_,m⟩:O)
  have h := sq_eq_zero_iff.mp ((r.pow 2).unique p)
  rwa [h] at r

variable {E : IntermediateField ℂ K}
theorem injectW1f (inc : ∀ v ∈ E, v ∈ O) (p : x ∈ E) (q : Reduces O x 0) : x=0 := by
  by_contra n
  have u := smulW1f q (inc _ (E.inv_mem p))
  rw [mul_inv_cancel₀ n] at u
  exact one_ne_zero ((Reduces.one O).unique u)
theorem divideW1f (inc : ∀ v ∈ E, v ∈ O) (p : x ∈ E) (n : x≠0) (q : x*y ∈ O) :
    y ∈ O := by
  have u := O.toSubring.mul_mem (inc _ (E.inv_mem p)) q
  rwa [←mul_assoc,inv_mul_cancel₀ n,one_mul] at u

end QSR.Integration.Ord.AxisField.Lower
