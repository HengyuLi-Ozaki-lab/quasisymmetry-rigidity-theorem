import Data2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option maxRecDepth 150000
attribute [local instance] czW1f

namespace PackT
theorem scaledAdd2v {F : Type} [Field F] {x y z u v : F} (p : x=z^8*u) (q : y=z^8*v) :
    x+y=z^8*(u+v) := by rw [p,q,mul_add]
theorem scaledFixed2v {F : Type} [Field F] (c z : F) : c*z^8=z^8*c := mul_comm _ _
theorem scaledLeaf2v {F : Type} [Field F] (c a z : F) (d : ℕ) (small : d ≤ 8) (nz : z ≠ 0) :
    c*a^d*z^(8-d)=z^8*(c*(a/z)^d) := by
  rw [div_pow]
  have expo : z^8 = z^(8-d)*z^d := by rw [←pow_add,Nat.sub_add_cancel small]
  calc
    _ = c * ((a^d/z^d)*z^d)*z^(8-d) := by rw [div_mul_cancel₀ _ (pow_ne_zero d nz)]
    _ = z^8 * (c*(a^d/z^d)) := by rw [expo]; ac_rfl

theorem scaledOuter2v {F : Type} [Field F] (e : F) (n : ℕ) {x z u : F} (p : x=z^8*u) :
    e^n*x=z^8*(e^n*u) := by rw [p,mul_left_comm]

noncomputable def qeval {F : Type} [Field F] (σ : ℕ → F) : Term55 → F :=
  @Term55.rec (fun _ => F) σ (fun n => (n:F))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem same2v (σ : ℕ → K) (n : Term55) : qeval σ n = pval σ n := rfl

end PackT
end QSR.Integration.Ord.AxisField.Lower
