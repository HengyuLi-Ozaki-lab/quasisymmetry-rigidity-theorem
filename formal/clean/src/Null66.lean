import Row66
import Slots66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

theorem null_field66 (u1 : c.U = 1) :
    ((δ (k h))⁻¹)^4 * (c.e:K)^2 * read55 h r null66 = coords66 h c 0 := by
  have U : (c.e:K)*(((δ (k h))⁻¹)^2*δ (δ (k h))) = 1 :=
    c.first.symm.trans (congrArg Subtype.val u1)
  change ((δ (k h))⁻¹)^4 * (c.e:K)^2 *
    (4 * (δ (δ (k h)))^2 + (k h)^6 * (δ (δ (j h)))^2) = 4+(k h)^6*(c.V:K)^2
  have V : (c.V:K) = (c.e:K)*(((δ (k h))⁻¹)^2*δ (δ (j h))) := c.second
  have U2 : ((c.e:K)*(((δ (k h))⁻¹)^2*δ (δ (k h))))^2 = 1 := by rw [U,one_pow]
  rw [V]
  linear_combination 4 * U2

theorem null_split66 {F : Type} [Field F] (ε e s C x Q L : F) {n b : ℕ}
    (hn : 4 ≤ n) (hb : 2 ≤ b) :
    ε^n*e^b*(C*x-Q*L)/s + (ε^(n-4)*e^(b-2)*Q)*(ε^4*e^2*L/s) =
    ε^n*e^b*(C*x)/s := by
  have en : ε^(n-4) * ε^4 = ε^n := by rw [← pow_add,Nat.sub_add_cancel hn]
  have eb : e^(b-2) * e^2 = e^b := by rw [← pow_add,Nat.sub_add_cancel hb]
  rw [← mul_div_assoc,← add_div]
  congr 1
  linear_combination (e^(b-2)*e^2*Q*L)*en + (ε^n*Q*L)*eb

theorem vanishing66 {F : Type} [Field F] {R : ValuationSubring F}
    {ε e s C x : F} {v : ResidueField R} {n b : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (he : Reduces R ε 0)
    (hs : Reduces R (e/s) v) (hc : C ∈ R)
    (bound : ε^(n-1)*e^(b-1)*x ∈ R) :
    Reduces R (ε^n*e^b*(C*x)/s) 0 := by
  have z := ((he.mul hs).mul (Reduces.self (⟨_,hc⟩ : R))).mul (Reduces.self (⟨_,bound⟩ : R))
  rw [zero_mul,zero_mul,zero_mul] at z
  change Reduces R (ε*(e/s)*C*(ε^(n-1)*e^(b-1)*x)) 0 at z
  have en : ε^(n-1)*ε = ε^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have eb : e^(b-1)*e = e^b := by rw [← pow_succ,Nat.sub_add_cancel hb]
  rw [← en,← eb]
  convert z using 1
  ring

end QSR.Integration.Ord.AxisField.Fast
