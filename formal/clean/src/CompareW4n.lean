import SpectralW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}
theorem Quiet.pair5 (p : Quiet O M r t 2 (x+y)) (c : Clock O M r)
    (mx : x∈M) (my : y∈M)
    (rx : Tiny134 O t (hop r 4 x)) (ry : Tiny134 O t (hop r 2 y)) :
    Tiny134 O t x ∧ Tiny134 O t y := by
  have hy := (p.shift c 2).tiny c (show (2:ℤ) ≤ 4 by decide) (by
    rw [hop_add,hop_add,hop_comm r 4 2 x]
    exact (hop_tiny c _ (hop_mem c _ mx) rx).add (hop_tiny c _ (hop_mem c _ my) ry))
  have hx := (p.shift c 4).tiny c (le_refl 2) (by
    rw [hop_add,hop_add,hop_comm r 2 4 y]
    exact (hop_tiny c _ (hop_mem c _ mx) rx).add (hop_tiny c _ (hop_mem c _ my) ry))
  rw [hop_add] at hy hx
  constructor
  · apply Tiny134.unit138 c.co 2 (by decide)
    rw [show ((2:ℤ):K)*x=hop r 2 x+hop r 2 y-hop r 2 y-hop r 4 x by
      unfold hop;push_cast;ring]
    exact (hy.sub ry).sub rx
  · apply Tiny134.unit138 c.co 2 (by decide)
    rw [show ((2:ℤ):K)*y=hop r 2 y-(hop r 4 x+hop r 4 y-hop r 4 x) by
      unfold hop;push_cast;ring]
    exact ry.sub (hx.sub rx)


theorem enlargeTiny5 (n : x≠0) (small : Tiny134 O x z) (ratio : x/t∈O) :
    Tiny134 O t z := by
  unfold Tiny134
  have g := small.mul ratio
  unfold Tiny134 at g
  rwa [mul_div_assoc,mul_comm,div_mul_div_cancel₀ n] at g

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

