import FinalTD
import Rows0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTK
open FaceZ





structure Order where
  ok : Bool
  x : ℕ
  y : ℕ
noncomputable def OrdPlus (a b : Order) : Order :=
  ⟨a.ok && b.ok && decide (a.x=b.x) && decide (a.y=b.y),a.x,a.y⟩
noncomputable def OrdMul (a b : Order) : Order := ⟨a.ok && b.ok,a.x+b.x,a.y+b.y⟩
noncomputable def OrdPow (a : Order) (n : ℕ) : Order := ⟨a.ok,a.x*n,a.y*n⟩
noncomputable def weights (q : ℕ → Order) : Expr68 → Order :=
  @Expr68.rec (fun _ => Order) q (fun _ => ⟨true,0,0⟩) (fun _ a => a)
    (fun _ _ a b => OrdMul a b) (fun _ _ a b => OrdPlus a b) (fun _ n a => OrdPow a n)
variable {s t : K} {x y : K} {x₀ y₀ : ResidueField O}
def Read (O : ValuationSubring K) (s t : K) (a : Order) (x : K) (x₀ : ResidueField O) : Prop :=
  a.ok=true → Reduces O (s^a.x*t^a.y*x) x₀

theorem Read.base {x : K} {x₀ : ResidueField O}
    (r : Reduces O x x₀) : Read O s t ⟨true,0,0⟩ x x₀ := by
  intro _
  change Reduces O (s^0*t^0*x) x₀
  rw [pow_zero,pow_zero,one_mul,one_mul]
  exact r

variable {a b : Order}
theorem Read.neg (u : Read O s t a x x₀) : Read O s t a (-x) (-x₀) := by
  intro ok
  rw [mul_neg]
  exact (u ok).neg

theorem Read.add (u : Read O s t a x x₀) (v : Read O s t b y y₀) :
    Read O s t (OrdPlus a b) (x+y) (x₀+y₀) := by
  intro ok
  simp only [OrdPlus,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ua,vb⟩,ex⟩,ey⟩ := ok
  change Reduces O (s^a.x*t^a.y*(x+y)) _
  rw [mul_add]
  apply (u ua).add
  rw [ex,ey]
  exact v vb

theorem Read.mul (u : Read O s t a x x₀) (v : Read O s t b y y₀) :
    Read O s t (OrdMul a b) (x*y) (x₀*y₀) := by
  intro ok
  obtain ⟨ua,vb⟩ := Bool.and_eq_true_iff.mp ok
  change Reduces O (s^(a.x+b.x)*t^(a.y+b.y)*(x*y)) _
  convert (u ua).mul (v vb) using 1
  rw [pow_add,pow_add]
  ring

theorem Read.pow (u : Read O s t a x x₀) (n : ℕ) :
    Read O s t (OrdPow a n) (x^n) (x₀^n) := by
  intro ok
  change Reduces O (s^(a.x*n)*t^(a.y*n)*(x^n)) _
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow]
  exact (u ok).pow n

theorem project (r : Remaining) {q : ℕ → Order} {τ : ℕ → Term55} {v : ℕ → ResidueField O}
    (u : ∀ i, Read O s t (q i) (readW0q h r (τ i)) (v i)) (z : Expr68) :
    Read O s t (weights q z) (readW0q h r (z.term τ)) (z.read v) := by
  induction z with
  | atom i => exact u i
  | lit n => exact Read.base (num O n)
  | neg _ ih => exact ih.neg
  | add _ _ p f => exact p.add f
  | mul _ _ p f => exact p.mul f
  | pow _ n p => exact p.pow n

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
