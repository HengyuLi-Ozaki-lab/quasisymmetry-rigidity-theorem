import Assembly53
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

variable {F : Type} [Field F] {O : ValuationSubring F} {t e x y : F} {a b c d : ℕ}

def Fits (O : ValuationSubring F) (t e : F) (a b : ℕ) (x : F) : Prop :=
  t^a*e^b*x ∈ O

theorem Fits.of_mem (h : x ∈ O) : Fits O t e 0 0 x := by
  simpa [Fits] using h

theorem Fits.mul (h : Fits O t e a b x) (g : Fits O t e c d y) :
    Fits O t e (a+c) (b+d) (x*y) := by
  have eq : t^(a+c)*e^(b+d)*(x*y)=(t^a*e^b*x)*(t^c*e^d*y) := by
    rw [pow_add,pow_add]
    ring
  unfold Fits
  rw [eq]
  exact O.mul_mem _ _ h g

theorem Fits.add (h : Fits O t e a b x) (g : Fits O t e a b y) :
    Fits O t e a b (x+y) := by
  unfold Fits
  rw [mul_add]
  exact O.add_mem _ _ h g

theorem Fits.up (h : Fits O t e a b x) (ht : t ∈ O) (he : e ∈ O)
    (p : a ≤ c) (q : b ≤ d) : Fits O t e c d x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le q
  unfold Fits
  have eq : t^(a+m)*e^(b+n)*x=t^m*e^n*(t^a*e^b*x) := by
    rw [pow_add,pow_add]
    ring
  rw [eq]
  exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem ht _) (O.pow_mem he _)) h

end QSR.Integration.Ord.AxisField.Lower
