import Data114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}
variable {h} {ρ E G k z x : K}
theorem Shift114.add (p : Shift114 h O ρ E G k z) (q : Shift114 h O ρ E G k x) :
    Shift114 h O ρ E G k (z+x) := by
  refine ⟨add_mem p.mem q.mem,?_,?_⟩
  · convert p.red.add q.red using 1 <;> ring
  · rw [map_add]
    convert p.rate.add q.rate using 1 <;> ring

theorem Shift114.sub (p : Shift114 h O ρ E G k z) (q : Shift114 h O ρ E G k x) :
    Shift114 h O ρ E G k (z-x) := by
  refine ⟨sub_mem p.mem q.mem,?_,?_⟩
  · convert p.red.sub q.red using 1 <;> ring
  · rw [map_sub]
    convert p.rate.sub q.rate using 1 <;> ring

theorem Mode114.mul {t l : ResidueField O} {j : K} (p : Mode114 h O ρ E G k z)
    (ng : G ≠ 0) (mx : x ∈ intrinsic h) (sx : Reduces O (x/G) t)
    (dx : Reduces O ((ρ*δ x-x)/E) l) (eq : k=j+1) : Shift114 h O ρ E G j (z*x) := by
  refine ⟨mul_mem p.mem mx,?_,?_⟩
  · convert p.red.mul sx using 1 <;> ring
  · have term : Reduces O ((ρ*δ z+k*z)*x/E) 0 := by
      have u := p.rate.mul sx
      rw [div_mul_div_comm,mul_assoc _ G x,mul_comm G x,← mul_assoc,
        mul_div_mul_right _ _ ng,zero_mul] at u
      exact u
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    rw [eq] at term
    convert term.add (p.red.mul dx) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

