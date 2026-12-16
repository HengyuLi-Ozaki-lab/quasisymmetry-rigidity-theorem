import PointsW4m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

theorem permitted (mem : ∀ j, j<16 → σ j ∈ R) (f : Form65)
    (ok : good131 f = true) : f.eval σ ∈ R := by
  induction f with
  | lit z => exact intCast_mem R z
  | atom i => exact mem i (of_decide_eq_true ok)
  | add _ _ a c =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact R.add_mem (a x) (c y)
  | mul _ _ a c =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact R.mul_mem (a x) (c y)

theorem approximate {q : K} {T : ℕ → Form65}
    (mem : ∀ j, j<16 → σ j ∈ R) (law : ∀ i, i < 16 → Fil R A d 3 2 (q*Drift4d.D r (σ i)-(T i).eval σ))
    (f : Form65) (ok : good131 f = true) :
    Fil R A d 3 2 (q*Drift4d.D r (f.eval σ) - (diff131 T f).eval σ) := by
  induction f with
  | lit n =>
    change Fil _ _ _ _ _ (q*Drift4d.D r (n:K)-((0:ℤ):K))
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero,sub_zero]
    exact Fil.zero _ _ _ _ _
  | atom i =>
    change decide (i < 16) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change Fil _ _ _ _ _ (q*Drift4d.D r (x.eval σ+y.eval σ)-((diff131 T x).eval σ+(diff131 T y).eval σ))
    convert (hx a).add (hy b) using 1
    rw [map_add]
    ring
  | mul x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change Fil _ _ _ _ _ (q*Drift4d.D r (x.eval σ*y.eval σ)-
      ((diff131 T x).eval σ*y.eval σ+x.eval σ*(diff131 T y).eval σ))
    convert ((hx a).right (permitted mem y b)).add ((hy b).mul (permitted mem x a)) using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring


end Face4m
end QSR.Integration.Ord.AxisField.Lower
