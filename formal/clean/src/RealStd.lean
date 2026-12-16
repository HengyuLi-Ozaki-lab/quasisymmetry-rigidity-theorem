import TwoStd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

theorem realY (h : Ready u m) : conjugateK (valY h)=valY h := by
  rw [relY,map_mul,realU,(realCoords0h h).2]

theorem pos (m : Mark Ω B Ψ) : 0<scaleA m :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero m.a_ne)) (pow_pos m.laws.elliptic _)

theorem curve (eq : sqU h=point h^2+realInclusion 0) :
    valY h^2=q68 h/2*pol (realInclusion 0) (realInclusion (scaleA m)) (point h) := by
  rw [relY,pol,←eq,←norm_eq]
  linear_combination (form h)/2

theorem secondSheet (eq : sqU h=point h^2+realInclusion 0)
    (tk : Transcendental ℂ (k h))
    (reg : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → Z₀ h∈O)
    (b a c : ℝ) (read : ∀ P : ValuationSubring K, ConstantsIn P →
      Reduces P (point h-realInclusion b) 0 →
      Reduces P (realInclusion a*valY h+realInclusion c) 0) : c=0 := by
  have tx := pointTrans eq tk
  apply vanishes tx _ _ b a c read
  · apply outside tx (point_real h) (realY h)
    · intro O co ix
      have ik := at_finite eq co ix
      exact val_mem co ik (reg O co ik)
    intro O co sm t y
    have i := as_member sm
    have ic := c_mem h co
    have j : (q68 h/2)*point h*(-point h^2+4*(point h+1))∈O := by
      rw [div_eq_mul_inv]
      exact prod (prod (prod ic (reciprocal co 2)) i)
        (sum (minus (pwr i)) (prod (numeral co 4) (sum i O.one_mem)))
    have z := smulW1f sm j
    have p : valY h^2+realInclusion (m.a*m.b*scaleA m)=
        point h*(q68 h/2*point h*(-point h^2+4*(point h+1))) := by
      rw [curve eq,pol,map_zero,map_mul,map_mul,
        show realInclusion m.a*realInclusion m.b=q68 h from rfl]
      ring
    rw [←p] at z
    have n := ((y.pow 2).add (co.specialize ((m.a*m.b*scaleA m:ℝ):ℂ))).unique z
    have zt : t^2+m.a*m.b*scaleA m=0 := by
      apply Complex.ofReal_injective
      apply (putConstant co).injective
      rwa [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_zero,map_zero,map_add,map_pow]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg t) (mul_pos m.laws.elliptic (pos m))).ne' zt
  · let F := IntermediateField.adjoin ℂ {point h}
    have i : point h∈F := IntermediateField.mem_adjoin_simple_self ℂ _
    have ic : q68 h∈F := F.mul_mem (F.algebraMap_mem (m.a:ℂ)) (F.algebraMap_mem (m.b:ℂ))
    have ia : realInclusion (scaleA m)∈F := F.algebraMap_mem (scaleA m:ℂ)
    rw [curve eq,pol,map_zero,add_zero]
    exact F.mul_mem (F.div_mem ic (show (2:K)∈F from ofNat_mem F 2)) (F.sub_mem
      (F.add_mem (F.neg_mem (pow_mem (pow_mem i 2) 2))
        (F.mul_mem (F.mul_mem (ofNat_mem F 4) (F.add_mem i F.one_mem)) (pow_mem i 2)))
      (F.mul_mem (ofNat_mem F 2) ia))

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
