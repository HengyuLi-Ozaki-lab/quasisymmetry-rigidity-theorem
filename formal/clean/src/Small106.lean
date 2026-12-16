import Terms106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {σ : K}

def Small106 (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (η σ : K) (n : ℕ) (x : K) : Prop :=
  Reduces O (( (k h)⁻¹^2*η^n*x/disc94 h r )/σ) 0

theorem small_add106 {p q : K} {n : ℕ}
    (hp : Small106 h r O η σ n p) (hq : Small106 h r O η σ n q) :
    Small106 h r O η σ n (p+q) := by
  unfold Small106 at *
  rw [mul_add,add_div,add_div]
  simpa only [zero_add] using hp.add hq

theorem small_pair106 {p : K} (n i j : ℕ) (le : i+j+1 ≤ n)
    (na : (k h)⁻¹ ≠ 0)
    (se : Reduces O (η/(k h)⁻¹^2/σ) 0)
    (c : (k h)⁻¹^4 * η^(n-1-(i+j)) * p ∈ O) {P : K}
    (mem : η^(i+j)*P/disc94 h r ∈ O) :
    Small106 h r O η σ n (p*P) := by
  have lo := (se.mul (Reduces.self (⟨_,c⟩ : O))).mul (Reduces.self (⟨_,mem⟩ : O))
  rw [zero_mul,zero_mul] at lo
  change Reduces O ((η/(k h)⁻¹^2/σ)*((k h)⁻¹^4*η^(n-1-(i+j))*p)*
      (η^(i+j)*P/disc94 h r)) 0 at lo
  unfold Small106
  have pw : η^(n-1-(i+j))*η^(i+j)*η=η^n := by
    rw [← pow_add,← pow_succ,show n-1-(i+j)+(i+j)+1=n by omega]
  convert lo using 1
  rw [← pw,show (k h)⁻¹^4=((k h)⁻¹^2)^2 by ring]
  generalize heq : (k h)⁻¹^2 = A
  have nA : A ≠ 0 := heq ▸ pow_ne_zero 2 na
  have aux : (η/A/σ)*(A^2*η^(n-1-(i+j))*p)=(η/σ)*A*η^(n-1-(i+j))*p := by
    rw [div_right_comm η A σ,pow_two,mul_assoc A A,mul_assoc A,← mul_assoc (η/σ/A),div_mul_cancel₀ _ nA]
    ring
  rw [aux]
  ring

theorem small_raw106 {p q : K} (j : ℕ)
    (nd : η/((k h)⁻¹^4*disc94 h r)/σ ∈ O)
    (lo : Reduces O ((k h)⁻¹^6*η^j*q) 0)
    (eq : q = -p) : Small106 h r O η σ (j+1) p := by
  have z := (lo.mul (Reduces.self (⟨_,nd⟩:O))).neg
  rw [zero_mul,neg_zero] at z
  change Reduces O (-((k h)⁻¹^6*η^j*q*(η/((k h)⁻¹^4*disc94 h r)/σ))) 0 at z
  have nk : (k h)⁻¹^4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  rw [eq,← mul_div_assoc,← mul_div_assoc,show (k h)⁻¹^6 = (k h)⁻¹^4*(k h)⁻¹^2 from pow_add _ 4 2,
    mul_assoc ((k h)⁻¹^4),mul_assoc ((k h)⁻¹^4),mul_assoc ((k h)⁻¹^4),
    mul_div_mul_left _ _ nk] at z
  unfold Small106
  convert z using 1
  rw [pow_succ]
  ring

theorem out106 {p q : K} {n : ℕ}
    (a : Small106 h r O η σ n (p+q)) (b : Small106 h r O η σ n q) :
    Small106 h r O η σ n p := by
  unfold Small106 at *
  convert a.sub b using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

