import Slow114
import Shift114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {Z ρ E G X : K}

theorem Slow114.mode {j : ℕ} (p : Slow114 h O X)
    (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (mz : Z ∈ intrinsic h)
    (iz : Reduces O (1/Z) 0) (sr : Reduces O (ρ/E) 0)
    (rg : Reduces O G 0) (nj : j ≠ 0) : Mode114 h O ρ E G (j:K) (X/Z^j) := by
  have nz' := pow_ne_zero j nz
  have d : ρ*δ (Z^j)=(j:K)*Z^j := by
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    calc
      _ = (j:K)*(Z^(j-1)*(ρ*δ Z)) := by ring
      _ = _ := by rw [clock,← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr nj)]
  have law : ρ*δ (X/Z^j)+(j:K)*(X/Z^j)=ρ*δ X/Z^j := by
    rw [deriv_div δ _ _ nz',← mul_div_assoc,mul_sub,← mul_assoc,mul_left_comm ρ X,d]
    generalize he : Z^j = Y
    rw [he] at nz'
    field_simp [nz']
    ring
  have inv := iz.pow j
  rw [div_pow,one_pow,zero_pow nj] at inv
  refine ⟨div_mem p.mem (pow_mem mz j),?_,?_⟩
  · have z := (Reduces.self (⟨_,p.ring⟩:O)).mul inv
    rw [mul_zero,mul_one_div] at z
    exact z
  · rw [law]
    have a := ((sr.mul (Reduces.self (⟨_,p.diff⟩:O))).mul inv).mul rg
    simp only [zero_mul, mul_zero] at a
    change Reduces O (ρ/E*δ X*(1/Z^j)*G) 0 at a
    convert a using 1
    ring

theorem Slow114.spin {j : ℕ} (p : Slow114 h O X)
    (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (mz : Z ∈ intrinsic h)
    (iz : Reduces O (1/Z) 0) (sr : Reduces O (ρ/E) 0)
    (ng : G ≠ 0) (rg : Reduces O G 0)
    (mg : G ∈ intrinsic h) (dg : Reduces O ((ρ*δ G-G)/E) 0) :
    Shift114 h O ρ E G (j:K) (X/Z^(j+1)*G) := by
  have mode := p.mode nz clock mz iz sr rg (Nat.succ_ne_zero j)
  exact mode.mul ng mg (by rw [div_self ng];exact Reduces.one O) dg (by push_cast <;> rfl)

end QSR.Integration.Ord.AxisField.Lower

