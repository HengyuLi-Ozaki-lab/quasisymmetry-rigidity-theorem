import Data105

/-! Leading scaled rates after the branch-I lift. No comparison of the
scale σ with curvature is used, and no cancellation of σ is required. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

theorem base105 {O : ValuationSubring K} (co : ConstantsIn O)
    {ρ E T V G σ : K} {z g : ResidueField O}
    (s : Seed105 O ρ E T V G σ z g) : Base105 O ρ E T V G σ z g := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have one := Reduces.one O
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨dt,_,dg,pm⟩ := s.sol
  have sq : Reduces O (G*(V-1)/E) 1 := by
    have q := pm.div s.rm one_ne_zero
    convert q using 1
    · apply (eq_div_iff (s.rm.nonzero one_ne_zero)).2
      rw [mul_comm,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ s.ng,mul_comm]
    · ring
  have sm := s.rm.mul s.sg
  rw [← mul_div_assoc,div_mul_cancel₀ _ s.ng,one_mul] at sm
  -- M - G - G(T+1) - 2(T+1)^2 = 2(V-1).
  have sp₂ : Reduces O (2*((V-1)/σ)) 0 := by
    have t := s.rt.add one
    convert ((sm.sub s.sg).sub (t.mul s.sg)).sub ((two.mul t).mul s.sz) using 1 <;> ring
  have sp := sp₂.div two two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero,zero_div] at sp
  have se : Reduces O ((E/G)/σ) 0 := by
    have q := sp.div sq one_ne_zero
    rw [zero_div] at q
    convert q using 1
    apply (eq_div_iff (sq.nonzero one_ne_zero)).2
    rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ s.ng,
      mul_div_cancel_left₀ _ s.ne]
  have ee := s.re.mul s.sg
  rw [← mul_div_assoc,div_mul_cancel₀ _ s.ng,zero_mul] at ee
  have sb : Reduces O ((V+T+G)/σ) (z+g) := by
    convert (sp.add s.sz).add s.sg using 1 <;> ring
  refine ⟨sp,sq,se,ee,sb,sm,?_,?_⟩
  · have q := dt.mul ee
    rw [← mul_div_assoc,div_mul_cancel₀ _ s.ne,mul_zero] at q
    convert (q.add ((one.add s.rt).neg.mul sb)).add (s.rt.mul s.sg) using 1 <;> ring
  · have q := dg.mul ee
    rw [← mul_div_assoc,div_mul_cancel₀ _ s.ne,mul_zero] at q
    convert q.add (((s.rv.sub one).add s.rt).neg.mul s.sg) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
