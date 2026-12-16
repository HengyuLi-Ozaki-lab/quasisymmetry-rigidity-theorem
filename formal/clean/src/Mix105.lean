import Data105

/-! The correction of the product PM/E at the rotating centre. The
unknown n cancels identically, before any specialization of its size. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6400000
set_option maxRecDepth 12000

theorem mix105 {O : ValuationSubring K} (co : ConstantsIn O)
    {ρ E T V G σ U F L c n : K} {z g : ResidueField O}
    (s : Seed105 O ρ E T V G σ z g) (b : Base105 O ρ E T V G σ z g)
    (p : Reduces O ((V+2*T+U+G)/E) 0)
    (w : Reduces O ((F-L+V*T-U+G*V)/E) (-2))
    (dp : Reduces O (((F-(1+2*(V-1))*V) + 2*(U-T^2-(V-1)*T) +
      (L-(T+2*(V-1))*U) - (V-1+T)*G)/E) 0)
    (p1 : Reduces O (((V+2*T+U+G)/E-(2*c+n))/σ) z)
    (w1 : Reduces O (((F-L+V*T-U+G*V)/E-(-2-4*c+n))/σ) (-z+2*g))
    (f1 : Reduces O (((T*F+2*V*U+L)/E-(1-2*c))/σ) (3*z)) :
    let B := V+T+G
    let P := V-1
    let M := 2*B+G*T+2*T*(T+1)
    Reduces O ((P*M/E-1-8*c)/σ) (-2*z-2*g) := by
  intro B P M
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  -- The coefficient of p after subtracting 2 is
  -- (T+1)(T-1) + (2T+6)(V-1). It is multiplied by the unshifted p.
  have coeff := (s.sz.mul (s.rt.sub (Reduces.one O))).add (((two.mul s.rt).add six).mul b.sp)
  have sum := ((s.sz.mul (dp.add w)).add (coeff.mul p)).add (two.mul ((p1.sub w1).sub f1))
  convert sum.div two two_ne_zero using 1
  · dsimp only [M,B,P]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower
