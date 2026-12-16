import Final0as
import ApplyTb
import ScaleTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

structure Scale (h : Ready u m) (O : ValuationSubring K) where
  D : Derivation ℂ K K
  j : ℕ
  z : K
  co : ConstantsIn O
  d : ℂ
  u₂ : j≤2
  p : Normal0as.Probe (intrinsic h) O (k h)⁻¹ D j z (putConstant co d)
  hd : ∀ x∈intrinsic h, δ x= -(X h)*((k h)⁻¹*D x)

def Scale.Jet (p : Scale h O) (x : K) (a b : ℂ) : Prop :=
  Normal0as.Marked (intrinsic h) O p.D p.j p.z x (putConstant p.co a) (putConstant p.co b)

variable {p : Scale h O} {x y : K} {a b v w : ℂ}

theorem Scale.constant (p : Scale h O) (a : ℂ) : p.Jet (c a) a 0 := by
  unfold Jet;rw [map_zero];exact p.p.val _

theorem Scale.lit (p : Scale h O) (n : ℕ) : p.Jet n n 0 := by
  unfold Jet;rw [map_zero,map_natCast];exact p.p.num _

theorem Scale.param (p : Scale h O) : p.Jet (k h)⁻¹ 0 0 := by
  unfold Jet;rw [map_zero];exact p.p.param

theorem Scale.Jet.neg (g : p.Jet x a b) : p.Jet (-x) (-a) (-b) := by
  unfold Jet at *;rw [map_neg,map_neg];exact g.neg

theorem Scale.Jet.add (g : p.Jet x a b) (f : p.Jet y v w) : p.Jet (x+y) (a+v) (b+w) := by
  unfold Jet at *;rw [map_add,map_add];exact g.add f

theorem Scale.Jet.mul (g : p.Jet x a b) (f : p.Jet y v w) :
    p.Jet (x*y) (a*v) (b*v+a*w) := by
  unfold Jet at *;rw [map_mul,map_add,map_mul,map_mul];exact g.mul f p.p

theorem Scale.Jet.derive (g : p.Jet x a b) (f : p.Jet (X h) w v) :
    p.Jet (δ x) 0 (-(p.d*w)*b) := by
  unfold Jet at *
  have m := f.neg.mul (g.euler p.p) p.p
  rw [p.hd _ g.mx,map_zero]
  convert m using 1
  · ring
  · simp only [map_mul,map_neg];ring

theorem scaleStep {s : K} {D : Derivation ℂ K K}
    (g : Normal0as.Clock (intrinsic h) O s D) (m : x∈intrinsic h)
    (v : x/s^2∈O) : D x/s∈O := by
  by_cases nx : x=0
  · rw [nx,map_zero,zero_div];exact O.zero_mem
  convert O.mul_mem _ _ (g.log _ m) v using 1
  field_simp [g.ns];ring

theorem Scale.Jet.zero_rate (g : p.Jet x a b) (v : k h^2*x∈O) : b=0 := by
  unfold Jet at g
  have v' : x/(k h)⁻¹^2∈O := by rw [div_eq_mul_inv,inv_pow,inv_inv,mul_comm];exact v
  have dx := scaleStep p.p.toClock g.mx v'
  have z : p.D^[p.j] x∈O := by
    have t := p.p.pos
    have u := p.u₂
    rcases (show p.j=1 ∨ p.j=2 by omega) with e|e
    · rw [e,Function.iterate_one]
      have f := O.mul_mem _ _ dx (as_member p.p.ts)
      rwa [div_mul_cancel₀ _ p.p.ns] at f
    · rw [e,Function.iterate_succ_apply',Function.iterate_one]
      have m := p.p.log _ (p.p.closed _ g.mx)
      by_cases n : p.D x=0
      · rw [n,map_zero];exact O.zero_mem
      convert O.mul_mem _ _ m dx using 1
      have eq (s a b : K) (ns : s≠0) (na : a≠0) : b=s*b/a*(a/s) := by field_simp
      exact eq _ _ _ p.p.ns n
  exact (map_eq_zero_iff (putConstant p.co) (putConstant p.co).injective).mp
    (g.top.unique (p.p.small z))

end QSR.Integration.Ord.AxisField.Lower.FractionTj
