import MoveAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


open CrossAJ
variable {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd : K}

theorem rateNext {x : K} {a b : ResidueField O} (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (rx : Reduces O x a) (dx : Pair74 h O η 1 a b) :
    Reduces O (η*δ x) b := by
  have d := replace2g g dx mx (by rwa [one_mul])
  rw [one_mul] at d
  exact d

theorem jets (co : ConstantsIn O) (g : Tangent69 h O η)
    {u v w₀ : ResidueField O}
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd)
    (ru : Reduces O uu u) (rp : Reduces O xx1 (-u*v)) (rwd : Reduces O wwd w₀)
    (du : Pair74 h O η 1 u ((1+u^2)*v)) (dv : Pair74 h O η 1 v (-2*v+u*v^2)) :
    Reduces O vv v ∧ Reduces O xx2 (2*u*v-v^2) ∧
    Reduces O xx3 (-2*u^2*v^2+u*v^3-4*u*v+6*v^2) ∧
    Reduces O yy2 (-u*v^2-2*v) ∧ Reduces O yy3 (8*u*v^2-v^3+4*v) := by
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have q := rwd.mul (g.tiny.pow 2)
  have rv : Reduces O vv v := by
    have o := rateNext g f.muu ru du
    rw [f.duu] at o
    convert (o.add (ru.mul q)).add (ru.mul rp) using 1 <;> ring
  have rH : Reduces O yy2 (-u*v^2-2*v) := by
    have o := rateNext g f.mvv rv dv
    rw [f.dvv] at o
    convert (o.add ((n2.mul rv).mul q)).add ((n2.mul rv).mul rp) using 1 <;> ring
  have dp := negPair74 (du.times dv)
  rw [← neg_mul] at dp
  have rD : Reduces O xx2 (2*u*v-v^2) := by
    have o := rateNext g f.mxx1 rp dp
    rw [f.dxx1] at o
    convert (o.add ((n2.mul rp).mul q)).add ((n2.mul rp).mul rp) using 1 <;> ring
  have dH := (negPair74 (du.times (dv.times dv))).add (negPair74 (dv.num 2))
  have dD := ((du.times dv).num 2).add (negPair74 (dv.times dv))
  simp only [Nat.cast_ofNat] at dH dD
  refine ⟨rv,rD,?_,rH,?_⟩
  · have rx := rD
    rw [sq v,sub_eq_add_neg,mul_assoc] at rx
    have o := rateNext g f.mxx2 rx dD
    rw [f.dxx2] at o
    convert (o.add ((n3.mul rD).mul q)).add ((n3.mul rp).mul rD) using 1 <;> ring
  · have rx := rH
    rw [sq v,sub_eq_add_neg,neg_mul] at rx
    have o := rateNext g f.myy2 rx dH
    rw [f.dyy2] at o
    convert (o.add ((n3.mul rH).mul q)).add ((n3.mul rp).mul rH) using 1 <;> ring

theorem evolve (g : Tangent69 h O η)
    {u v w₀ E : ResidueField O}
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd)
    (rp : Reduces O xx1 (-u*v)) (rwd : Reduces O wwd w₀) (le : Lin O ρ η 0 0 E) :
    Pair74 h O η ρ E (u*v*E) := by
  have e := le.step
  rw [sub_zero] at e
  refine ⟨_,g.inside,e,?_⟩
  rw [mul_assoc,f.dη]
  convert e.mul (rp.add (rwd.mul (g.tiny.pow 2))).neg using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.CrossAM
