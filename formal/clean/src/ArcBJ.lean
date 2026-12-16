import DeflateBJ
import PlainBJ
import VanPBJ
import VanHBJ
import VanGBJ
import VanBBJ
import VanCBJ
import VanFBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

structure Arc (O : ValuationSubring K) (σ : ℕ → K) (ρ θ : K) : Prop where
  nt : θ≠0
  st : Reduces O θ 0
  nv : σ 9≠0
  chart : ∃ ω, ω 0^2= -1 ∧ curve ω θ=σ ∧ ∀ x, x∈O → At O (curve ω x) ρ

variable {O : ValuationSubring K} {ρ θ : K} {σ : ℕ → K}
variable [CharZero (ResidueField O)]

theorem ninth (ω : ℕ → K) (x : K) : curve ω x 9=x*ω 9 := by
  change ((0:ℤ):K)+x*ω 9=x*ω 9
  rw [Int.cast_zero,zero_add]

theorem Arc.uniform (arc : Arc O σ ρ θ) {f : Form65} (order : through1 f=true)
    (bounds : ∀ {τ}, At O τ ρ → τ 9≠0 → Tiny134 O (ρ^9) (f.eval τ)) :
    Tiny134 O (θ^2*ρ^9) (f.eval σ) := by
  obtain ⟨ω,eq,rfl,h⟩ := arc.chart
  have v := arc.nv
  rw [ninth] at v
  have w := right_ne_zero_of_mul v
  apply deflate (g:=fun t => f.eval (curve ω t)) arc.st arc.nt (order2 eq order)
  intro n hn
  have u := unitProbe arc.st n
  apply bounds (h _ (as_member u))
  rw [ninth]
  exact mul_ne_zero (fun e => (Nat.cast_ne_zero.mpr hn) (u.unique (by rw [e];exact Reduces.zero O))) w

theorem Arc.marked (arc : Arc O σ ρ θ) {f : Form65} (order : through2 f=true)
    (bounds : ∀ {τ}, At O τ ρ → τ 9≠0 → Tiny134 O (τ 9*ρ^9) (f.eval τ)) :
    Tiny134 O (σ 9*(θ^2*ρ^9)) (f.eval σ) := by
  obtain ⟨ω,eq,rfl,h⟩ := arc.chart
  have v := arc.nv
  rw [ninth] at v
  have w := right_ne_zero_of_mul v
  rw [ninth,show θ*ω 9*(θ^2*ρ^9)=θ^3*(ω 9*ρ^9) by ring]
  apply deflate (g:=fun t => f.eval (curve ω t)) arc.st arc.nt (order3 eq order)
  intro n hn
  have u := unitProbe arc.st n
  have p : curve ω (θ+n) 9≠0 := by
    rw [ninth]
    exact mul_ne_zero (fun e => (Nat.cast_ne_zero.mpr hn) (u.unique (by rw [e];exact Reduces.zero O))) w
  have m := bounds (h _ (as_member u)) p
  rw [ninth,mul_assoc] at m
  have z := smulW1f m (as_member u)
  rw [mul_comm _ (θ+n),←mul_div_assoc,mul_div_mul_left _ _ (left_ne_zero_of_mul (show (θ+n)*ω 9≠0 by rw [←ninth];exact p))] at z
  exact z

theorem Arc.defects (v : Arc O σ ρ θ) :
    (Tiny134 O (σ 9*(θ^2*ρ^9)) (resP.eval σ) ∧ Tiny134 O (σ 9*(θ^2*ρ^9)) (resH.eval σ) ∧
      Tiny134 O (σ 9*(θ^2*ρ^9)) (resG.eval σ) ∧ Tiny134 O (θ^2*ρ^9) (resB.eval σ)) ∧
    Tiny134 O (θ^2*ρ^9) (errC.eval σ) ∧ Tiny134 O (θ^2*ρ^9) (errF.eval σ) := by
  have c := v.uniform vanishC corrC
  have f := v.uniform vanishF corrF
  refine ⟨⟨v.marked vanishP (fun l n => (physical l n).p),v.marked vanishH (fun l n => (physical l n).h),
    v.marked vanishG (fun l n => (physical l n).g),v.uniform vanishB (fun l n => (physical l n).b)⟩,c,f⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
