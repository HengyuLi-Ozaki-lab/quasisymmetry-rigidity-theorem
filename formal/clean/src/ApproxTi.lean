import RateTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi
open QSR.Target QSR.LocalJet Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b c : ℂ}
open FastGe Normal0as
variable {z x : K}
variable {j : ℕ} {a d t : ResidueField O}
variable {x₀ x₁ xq : ℂ}

theorem reduceOne (p : Probe (intrinsic h) O s D 1 z t)
    (g : Marked (intrinsic h) O D 1 z x (putConstant p.co x₀) d) :
    Reduces O ((x-FastGe.c x₀)/(s*z)) (d/t) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have ms := p.ms
  have ns := p.ns
  have top : Reduces O (D x/z) d := g.top
  have r : Reduces O (s*D (s*z)/(s*z)) t := by simpa only [pow_one] using alphaRate p
  apply recover p.toClock (sub_mem g.mx ((intrinsic h).algebraMap_mem _))
    (mul_mem ms p.mz) (mul_ne_zero ns p.nz) _ r (nonzeroIW1i p.good)
  · rw [map_sub,Derivation.map_algebraMap,sub_zero,mul_div_mul_left _ _ ns]
    exact top
  · simpa only [sub_self] using g.rx.sub (p.co.specialize x₀)

theorem approxOne (p : Probe (intrinsic h) O s D 1 z t)
    (g : Marked (intrinsic h) O D 1 z x (putConstant p.co x₀) d)
    (r : Reader h O s (s*z) D q ν b c)
    (e : d=t*putConstant p.co xq) :
    r.approx x x₀ 0 xq := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  unfold Reader.approx
  simp only [FastGe.c,map_zero,zero_mul,sub_zero]
  have v := reduceOne p g
  rw [e,mul_div_cancel_left₀ _ (nonzeroIW1i p.good)] at v
  exact v

theorem reduceTwo (p : Probe (intrinsic h) O s D 2 z t)
    (g : Marked (intrinsic h) O D 2 z x (putConstant p.co x₀) d)
    (r₁ : Reduces O (D x) (putConstant p.co x₁)) :
    Reduces O ((x-FastGe.c x₀-FastGe.c x₁*s)/(s^2*z)) (d/(t-1)/t) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have ns := p.ns
  have mz := p.mz
  have nz := p.nz
  have top : Reduces O (D (D x)/z) d := g.top
  have rt : Reduces O (s*D (s*z)/(s*z)) (t-1) := by
    convert mulRate ns nz (baseRate p.toClock) p.rate using 1
    push_cast;ring
  have n : t-1≠0 := sub_ne_zero.mpr (by simpa only [Nat.cast_one] using p.gap 1)
  have u : Reduces O ((D x-FastGe.c x₁)/(s*z)) (d/(t-1)) := by
    apply recover p.toClock (sub_mem (p.closed _ g.mx) ((intrinsic h).algebraMap_mem _))
      (mul_mem p.ms p.mz) (mul_ne_zero ns nz) _ rt n
    · rw [map_sub,Derivation.map_algebraMap,sub_zero,mul_div_mul_left _ _ ns]
      exact top
    · simpa only [sub_self] using r₁.sub (p.co.specialize x₁)
  apply recover p.toClock (sub_mem (sub_mem g.mx ((intrinsic h).algebraMap_mem _))
    (mul_mem ((intrinsic h).algebraMap_mem _) p.ms))
    (mul_mem (pow_mem p.ms 2) mz) (mul_ne_zero (pow_ne_zero _ ns) nz) _ (alphaRate p)
      (nonzeroIW1i p.good)
  · simp only [map_sub,FastGe.c,Derivation.map_algebraMap,sub_zero,
        Derivation.leibniz,smul_eq_mul,mul_zero,add_zero,p.ds,mul_one]
    convert u using 1
    unfold FastGe.c
    field_simp;ring
  · simpa only [sub_self,mul_zero] using (g.rx.sub (p.co.specialize x₀)).sub
      ((p.co.specialize x₁).mul p.ts)

theorem approxTwo (p : Probe (intrinsic h) O s D 2 z t)
    (g : Marked (intrinsic h) O D 2 z x (putConstant p.co x₀) d)
    (r₁ : Reduces O (D x) (putConstant p.co x₁))
    (r : Reader h O s (s^2*z) D q ν b c)
    (e : d=t*putConstant p.co xq*(t-1)) :
    r.approx x x₀ x₁ xq := by
  have n : t-1≠0 := sub_ne_zero.mpr (by simpa only [Nat.cast_one] using p.gap 1)
  letI : CharZero (ResidueField O) := p.co.characteristic
  have v := reduceTwo p g r₁
  rw [e,mul_div_cancel_right₀ _ n,mul_div_cancel_left₀ _ (nonzeroIW1i p.good)] at v
  exact v

end QSR.Integration.Ord.AxisField.Lower.ReadingTi
