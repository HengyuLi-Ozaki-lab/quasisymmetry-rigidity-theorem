import Final2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}


def LogW1e (h : Ready u m) (O : ValuationSubring K) (η : K) : Prop :=
  ∀ z ∈ intrinsic h, η * δ z / z ∈ O

theorem Pair74.zeroLogW1e (g : LogW1e h O η) {N : K} {x d : ResidueField O}
    (a : Pair74 h O η N x d) (e : x=0) : d=0 := by
  obtain ⟨z,m,r,v⟩ := a
  rw [e] at r
  apply v.unique
  by_cases b : z = 0
  · rw [b,map_zero,mul_zero];exact Reduces.zero O
  have s := r.mul (Reduces.self (⟨_,g _ m⟩ : O))
  dsimp only at s
  rwa [zero_mul,mul_assoc N z,mul_div_cancel₀ _ b,← mul_assoc] at s

theorem Pair74.uniqueLogW1e (g : LogW1e h O η) {N : K} {x d e : ResidueField O}
    (p : Pair74 h O η N x d) (q : Pair74 h O η N x e) : d=e := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact (p.add (negPair74 q)).zeroLogW1e g (add_neg_cancel _)

end QSR.Integration.Ord.AxisField.Lower

