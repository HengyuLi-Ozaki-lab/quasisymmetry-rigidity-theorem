import Assembly130
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

noncomputable def diff131 (D : ℕ → Form65) : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) (fun _ => .lit 0) D
    (fun _ _ x y => .add x y) (fun x y a b => .add (.mul a y) (.mul x b))

noncomputable def good131 : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun i => decide (i < 16))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem diff_spec131 {σ : ℕ → K} {ρ : K} {D : ℕ → Form65}
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (D i).eval σ)
    (p : Form65) (ok : good131 p = true) :
    ρ*δ (p.eval σ) = (diff131 D p).eval σ := by
  induction p with
  | lit z =>
    change ρ*δ (z:K) = ((0:ℤ):K)
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero]
  | atom i =>
    change decide (i < 16) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (good131 x && good131 y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ + y.eval σ) =
      (diff131 D x).eval σ + (diff131 D y).eval σ
    rw [map_add,mul_add,hx ox,hy oy]
  | mul x y hx hy =>
    change (good131 x && good131 y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ * y.eval σ) =
      (diff131 D x).eval σ * y.eval σ + x.eval σ * (diff131 D y).eval σ
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,← hx ox,← hy oy]
    ring

theorem member131 {σ : ℕ → K} {O : ValuationSubring K}
    (mem : ∀ i, σ i ∈ O) (p : Form65) : p.eval σ ∈ O := by
  induction p with
  | lit z => exact intCast_mem O.toSubring z
  | atom i => exact mem i
  | add x y hx hy => exact O.add_mem _ _ hx hy
  | mul x y hx hy => exact O.mul_mem _ _ hx hy

theorem intrinsic131 {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) {σ : ℕ → K} (mem : ∀ i, σ i ∈ intrinsic h)
    (p : Form65) : p.eval σ ∈ intrinsic h := by
  induction p with
  | lit z => exact intCast_mem (intrinsic h) z
  | atom i => exact mem i
  | add x y hx hy => exact add_mem hx hy
  | mul x y hx hy => exact mul_mem hx hy

end QSR.Integration.Ord.AxisField.Lower
