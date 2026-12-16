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

theorem transfer {A R D H F G E u v w₀ : ResidueField O}
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) (eq : 2*u^2 + 4*u*v + v^2 - 2=0)
    (rr : Reduces O (ρ*(2*uu^2 + 4*uu*vv + vv^2 - 2)) R)
    (ru : Reduces O uu u) (rv : Reduces O vv v) (rwd : Reduces O wwd w₀)
    (le : Lin O ρ η 0 0 E)
    (lxx1 : Lin O ρ xx1 (-uu*vv) (-u*v) A)
    (lxx2 : Lin O ρ xx2 (2*uu*vv - vv^2) (2*u*v - v^2) D)
    (lxx3 : Lin O ρ xx3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-2*u^2*v^2 + u*v^3 - 4*u*v + 6*v^2) F)
    (lyy2 : Lin O ρ yy2 (-uu*vv^2 - 2*vv) (-u*v^2 - 2*v) H)
    (lyy3 : Lin O ρ yy3 (8*uu*vv^2 - vv^3 + 4*vv) (8*u*v^2 - v^3 + 4*v) G)
    : Pair74 h O η ρ A (A*u*v + D + H*u) ∧
      Pair74 h O η ρ R (-4*A*u*v - 2*A*v^2 - 4*A + 4*H*u + 2*H*v + 2*R*u*v) ∧
      Pair74 h O η ρ D (-A*v^2 + 3*D*u*v + F - 2*H*u + 2*H*v) ∧
      Pair74 h O η ρ H (-2*A*u*v^2 + 2*A*v + G + 5*H*u*v + 2*H) := by
  have lu := fixed ρ ru
  have lv := fixed ρ rv
  have lWD := fixed ρ rwd
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  refine ⟨?_,?_,?_,?_⟩
  · have r := ((((((((((((num O ρ 3).neg).mul lWD).mul (le.pow 2)).mul lu).mul lv).add (((((num O ρ 2).mul lWD).mul (le.pow 2)).mul lxx1).neg)).add (((((num O ρ 3).mul lu).mul lv).mul lxx1).neg)).add (lu.mul lyy2)).add (lv.pow 2)).add (((num O ρ 2).mul (lxx1.pow 2)).neg)).add lxx2)
    simp only [Nat.cast_ofNat,Nat.cast_one] at r
    have lz := Reduces.zero O
    have rv₀ := close r rr lz (by push_cast;ring)
    refine ⟨_,(sub_mem (f.mxx1) (mul_mem (neg_mem (f.muu)) (f.mvv))),lxx1.step,?_⟩
    convert rv₀ using 1
    · rw [mul_assoc]
      congr 1
      simp only [pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
        smul_eq_mul,o1,o2,o4,zero_mul,mul_zero,add_zero,zero_add]
      linear_combination (vv)*f.duu + (uu)*f.dvv + (1)*f.dxx1
    · push_cast
      linear_combination (0)*eq
  · have r := ((((((((((((((num O ρ 4).neg).mul lWD).mul (le.pow 2)).mul (lu.pow 2)).add ((((((num O ρ 12).mul lWD).mul (le.pow 2)).mul lu).mul lv).neg)).add (((((num O ρ 4).mul lWD).mul (le.pow 2)).mul (lv.pow 2)).neg)).add ((((num O ρ 4).mul (lu.pow 2)).mul lxx1).neg)).add (((((num O ρ 12).mul lu).mul lv).mul lxx1).neg)).add (((num O ρ 4).mul lu).mul lv)).add (((num O ρ 4).mul lu).mul lyy2)).add ((((num O ρ 4).mul (lv.pow 2)).mul lxx1).neg)).add ((num O ρ 4).mul (lv.pow 2))).add (((num O ρ 2).mul lv).mul lyy2))
    simp only [Nat.cast_ofNat,Nat.cast_one] at r
    have lz := ((num O ρ 2).mul lu).actual.mul rv
    have rv₀ := close r rr lz (by push_cast;ring)
    refine ⟨_,(sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 2) (pow_mem (f.muu) 2)) (mul_mem (mul_mem (ofNat_mem _ 4) (f.muu)) (f.mvv))) (pow_mem (f.mvv) 2)) (ofNat_mem _ 2)),rr,?_⟩
    convert rv₀ using 1
    · rw [mul_assoc]
      congr 1
      simp only [pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
        smul_eq_mul,o1,o2,o4,zero_mul,mul_zero,add_zero,zero_add]
      linear_combination (4*uu + 4*vv)*f.duu + (4*uu + 2*vv)*f.dvv
    · push_cast
      linear_combination (2*A)*eq
  · have r := ((((((((((((((num O ρ 6).mul lWD).mul (le.pow 2)).mul lu).mul lv).add (((((num O ρ 4).mul lWD).mul (le.pow 2)).mul (lv.pow 2)).neg)).add (((((num O ρ 3).mul lWD).mul (le.pow 2)).mul lxx2).neg)).add ((((num O ρ 6).mul lu).mul lv).mul lxx1)).add ((((num O ρ 2).mul lu).mul lyy2).neg)).add ((((num O ρ 4).mul (lv.pow 2)).mul lxx1).neg)).add (((num O ρ 2).mul (lv.pow 2)).neg)).add (((num O ρ 2).mul lv).mul lyy2)).add ((((num O ρ 3).mul lxx1).mul lxx2).neg)).add lxx3)
    simp only [Nat.cast_ofNat,Nat.cast_one] at r
    have lz := Reduces.zero O
    have rv₀ := close r rr lz (by push_cast;ring)
    refine ⟨_,(sub_mem (f.mxx2) (sub_mem (mul_mem (mul_mem (ofNat_mem _ 2) (f.muu)) (f.mvv)) (pow_mem (f.mvv) 2))),lxx2.step,?_⟩
    convert rv₀ using 1
    · rw [mul_assoc]
      congr 1
      simp only [pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
        smul_eq_mul,o1,o2,o4,zero_mul,mul_zero,add_zero,zero_add]
      linear_combination (-2*vv)*f.duu + (-2*uu + 2*vv)*f.dvv + (1)*f.dxx2
    · push_cast
      linear_combination (0)*eq
  · have r := (((((((((((((((num O ρ 5).neg).mul lWD).mul (le.pow 2)).mul lu).mul (lv.pow 2)).add (((((num O ρ 4).mul lWD).mul (le.pow 2)).mul lv).neg)).add (((((num O ρ 3).mul lWD).mul (le.pow 2)).mul lyy2).neg)).add (((((num O ρ 5).mul lu).mul (lv.pow 2)).mul lxx1).neg)).add ((((num O ρ 2).mul lu).mul lv).mul lyy2)).add (lv.pow 3)).add ((((num O ρ 4).mul lv).mul lxx1).neg)).add ((((num O ρ 3).mul lxx1).mul lyy2).neg)).add ((num O ρ 2).mul lyy2)).add lyy3)
    simp only [Nat.cast_ofNat,Nat.cast_one] at r
    have lz := Reduces.zero O
    have rv₀ := close r rr lz (by push_cast;ring)
    refine ⟨_,(sub_mem (f.myy2) (sub_mem (mul_mem (neg_mem (f.muu)) (pow_mem (f.mvv) 2)) (mul_mem (ofNat_mem _ 2) (f.mvv)))),lyy2.step,?_⟩
    convert rv₀ using 1
    · rw [mul_assoc]
      congr 1
      simp only [pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
        smul_eq_mul,o1,o2,o4,zero_mul,mul_zero,add_zero,zero_add]
      linear_combination (vv^2)*f.duu + (2*uu*vv + 2)*f.dvv + (1)*f.dyy2
    · push_cast
      linear_combination (0)*eq

end QSR.Integration.Ord.AxisField.Lower.CrossAM
