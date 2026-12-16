import DefsTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}

structure Jet (p : Reader h O s α D q ν b g) (x : K) (x₀ x₁ xq xν : ℂ) : Prop where
  mem : x∈intrinsic h
  pre : p.approx x x₀ x₁ xq
  high : p.read x=xν

theorem scale (p : Reader h O s α D q ν b g) (v : ℂ) (x : K) :
    p.read (c v*x) = v*p.read x := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem const_zero (p : Reader h O s α D q ν b g) (v : ℂ) : p.read (c v)=0 := by
  rw [←mul_one (c v),p.scale,p.unit,mul_zero]

theorem approx.base (e : p.approx x x₀ x₁ xq) :
    Reduces O (x-c x₀) 0 := by
  have a := smulW1f p.ra (as_member e)
  have f := smulW1f p.clock.ts (p.clock.co x₁)
  convert saddW1f a f using 1
  rw [mul_div_cancel₀ _ p.na]
  ring

theorem approx.reduce (e : p.approx x x₀ x₁ xq) :
    Reduces O x (putConstant p.clock.co x₀) := p.clock.co.shift e.base

theorem approx.member (e : p.approx x x₀ x₁ xq) : x∈O := as_member e.reduce

theorem approx.small (e : p.approx x x₀ x₁ xq) :
    Reduces O ((x-c x₀)*s/α) 0 := by
  convert saddW1f (smulW1f p.clock.ts (as_member e)) (smulW1f p.small (p.clock.co x₁)) using 1
  unfold c
  ring

theorem approx.cross (e : p.approx x x₀ x₁ xq) {z : K}
    (z0 : Reduces O (z/α) 0) : p.read (z*(x-c x₀))=0 := by
  have r : Reduces O ((z*((x-c x₀-c x₁*s)/α))/α) 0 := by
    convert smulW1f z0 (as_member e) using 1
    ring
  have id : z*(x-c x₀)=(z*((x-c x₀-c x₁*s)/α))*α+c x₁*(z*s) := by
    rw [mul_assoc,div_mul_cancel₀ _ p.na]
    ring
  rw [id,map_add,p.tiny r (.inr rfl),p.scale,p.tiny z0 (.inl rfl),mul_zero,add_zero]

theorem approx.residual (e : p.approx x x₀ x₁ xq) :
    Reduces O ((x-c x₀-c x₁*s-c xq*α)/α) 0 := by
  rw [sub_div,mul_div_cancel_right₀ _ p.na]
  simpa only [sub_self] using (show Reduces O _ _ from e).sub (p.clock.co.specialize xq)

theorem approx.pair (e : p.approx x x₀ x₁ xq) (f : p.approx y y₀ y₁ yq) :
    p.read ((x-c x₀)*(y-c y₀)) = b*(x₁*yq+xq*y₁)+g*(xq*yq) := by
  have u0 := f.cross e.residual
  have u1 := p.tiny f.residual (y:=s) (.inl rfl)
  have u2 := p.tiny f.residual (y:=α) (.inr rfl)
  have hv : (x-c x₀)*(y-c y₀)=
      (x-c x₀-c x₁*s-c xq*α)*(y-c y₀)+
      c x₁*((y-c y₀-c y₁*s-c yq*α)*s)+c xq*((y-c y₀-c y₁*s-c yq*α)*α)+
      c (x₁*y₁)*s^2+c (x₁*yq+xq*y₁)*(s*α)+c (xq*yq)*α^2 := by
    simp only [c,map_mul,map_add]
    ring
  rw [hv,map_add,map_add,map_add,map_add,map_add,u0,p.scale,p.scale,p.scale,p.scale,p.scale,
    u1,u2,p.ss,p.sa,p.aa]
  ring

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
