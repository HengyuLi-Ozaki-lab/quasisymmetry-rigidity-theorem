import Pair33
import Primitive33
import Marked33
import Symbols33

/-! The leading tests separately on M,Y and the two undifferentiated
parts of the physical curl. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def areaScale := (fr h r).a^2/(8*(k h)^4)
def dotScale := (fr h r).a^2/(16*(k h)^6)
def erest := Cubic.E δ (fr h r) (g h r) (p h r) -
    (fr h r).a * ((p h r).u 1 ()/k h + k h*j h*(p h r).v 0 ())

def Xlead (n : ℕ) := (4*k h/(fr h r).a)*δ^[n+1] (k h)
def Ylead (n : ℕ) := (2*(k h)^4/(fr h r).a)*δ^[n+1] (j h)

def SplitTests : Prop :=
  let J := f.x*δ f.y-f.y*δ f.x
  let M := Cubic.M (fr h r) (p h r)
  let Y := Cubic.Y (fr h r) (p h r)
  let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
  f.W 1 (Y - areaScale h r*δ J) ∧
  f.W 1 (M-j h*Y-dotScale h r*((δ f.x)^2+(δ f.y)^2+f.s*δ f.y/2)) ∧
  f.W 2 (Y0-areaScale h r*δ (δ J)) ∧
  f.W 2 (erest h r-j h*Y0-dotScale h r*(6*(δ f.x*δ (δ f.x)+δ f.y*δ (δ f.y))-f.s*δ (δ f.y)/2))

def JetTests : Prop :=
  let X := Xlead h r
  let Z := Ylead h r
  let S := 2*(f.x*X 1+f.y*Z 1)
  let M := Cubic.M (fr h r) (p h r)
  let Y := Cubic.Y (fr h r) (p h r)
  let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
  f.W 1 (Y - areaScale h r*(f.x*Z 2-f.y*X 2)) ∧
  f.W 1 (M-j h*Y-dotScale h r*((X 1)^2+(Z 1)^2+S*Z 1/2)) ∧
  f.W 2 (Y0-areaScale h r*(f.x*Z 3-f.y*X 3+X 1*Z 2-Z 1*X 2)) ∧
  f.W 2 (erest h r-j h*Y0-dotScale h r*(6*(X 1*X 2+Z 1*Z 2)-S*Z 2/2))

theorem scales :
    areaScale h r ∈ L h 0 ∧ areaScale h r ≠ 0 ∧ dotScale h r ∈ L h 0 ∧
    multiplier h r = 8*dotScale h r := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have a0 : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have km : k h ∈ L h 0 := (pair_mem δ (k h) (j h) (le_refl 0)).1
  have e : (8:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 8
  have c : (16:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 16
  refine ⟨div_mem (pow_mem a 2) (mul_mem e (pow_mem km 4)),
    div_ne_zero (pow_ne_zero 2 a0) (mul_ne_zero (by norm_num) (pow_ne_zero 4 (coeff h r).hk)),
    div_mem (pow_mem a 2) (mul_mem c (pow_mem km 6)),?_⟩
  unfold multiplier dotScale
  rw [div_mul_eq_div_div,div_mul_eq_div_div,← mul_div_assoc]
  ring

end QSR.Integration.Ord.AxisField.Third
