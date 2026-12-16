import TagsAC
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
namespace SmallAC
open FaceZ




open SmallAB
theorem evalInc (x : ℝ) : realInclusion x=algebraMap ℂ K (x:ℂ) := rfl

theorem slope_eq {a b l p r : ℂ} (na : a≠0)
    (u : b*l-2*b*r/a=4) :
    2*b*r-a*b*l+4*a=0 ∧ (4+2*p-b*l)/4=aux2 a b l p r/2 := by
  have v := div_mul_cancel₀ (2*b*r) na
  have t : 2*b*r-a*b*l+4*a=0 := by
    linear_combination -a*u - v
  refine ⟨t,?_⟩
  unfold aux2
  apply mul_left_cancel₀ na
  have q := div_mul_cancel₀ (b*r) (mul_ne_zero (show (2:ℂ)≠0 by norm_num) na)
  linear_combination t/8 + q/4

structure Tags (m : Mark Ω B Ψ) (r : Remaining) : Prop where
  raw : Required m r
  val : hub m r=algebraMap ℂ K (slope m r)
  rel : 2*realInclusion m.b*realInclusion (r.p₂ 2)-realInclusion m.a*realInclusion m.b*
    realInclusion m.lam+4*realInclusion m.a=0

theorem tags (r : Remaining) (v : Required m r) : Tags m r := by
  obtain ⟨e,t⟩ := slope_eq (p:=(r.p₂ 0:ℂ)) (Complex.ofReal_ne_zero.mpr m.a_ne) v.1
  refine ⟨v,?_,?_⟩
  · simpa only [hub,SmallAB.slope,SmallAB.u2,evalInc,
      map_add,map_mul,map_div₀,map_ofNat,map_sub] using congrArg (algebraMap ℂ K) t
  · simpa only [evalInc,map_add,map_mul,
      map_ofNat,map_sub,map_zero] using congrArg (algebraMap ℂ K) e

variable {r : Remaining}

theorem Tags.zero0 (u' : Tags m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag0) := by
  have z := runCode_spec h r tag0
  rw [readtag0] at z
  convert z using 1
  symm
  exact u'.rel

theorem Tags.zero1 (u' : Tags m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag1) := by
  have z := runCode_spec h r tag1
  rw [readtag1] at z
  convert z using 1
  symm
  have e := congrArg (algebraMap ℂ K) u'.raw.2.1
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero,map_neg] at e
  simp only [evalInc,u'.val]
  linear_combination e

theorem Tags.zero2 (u' : Tags m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag2) := by
  have z := runCode_spec h r tag2
  rw [readtag2] at z
  convert z using 1
  symm
  have e := congrArg (algebraMap ℂ K) u'.raw.2.2.1
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero,map_neg] at e
  simp only [evalInc,u'.val]
  linear_combination e

theorem Tags.zero3 (u' : Tags m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag3) := by
  have z := runCode_spec h r tag3
  rw [readtag3] at z
  convert z using 1
  symm
  have e := congrArg (algebraMap ℂ K) u'.raw.2.2.2.1
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero,map_neg] at e
  simp only [evalInc,u'.val]
  linear_combination e

theorem Tags.zero4 (u' : Tags m r) (h : Ready u m) :
    PackT.Correct (symbolW0q h r) 0 (runCode tag4) := by
  have z := runCode_spec h r tag4
  rw [readtag4] at z
  convert z using 1
  symm
  have e := congrArg (algebraMap ℂ K) u'.raw.2.2.2.2
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_zero,map_neg] at e
  simp only [evalInc,u'.val]
  linear_combination e

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
