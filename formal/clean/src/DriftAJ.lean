import QuadAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


structure Flow (h : Ready u m) (η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd : K) : Prop where
  mη : η∈intrinsic h
  muu : uu∈intrinsic h
  mvv : vv∈intrinsic h
  mxx1 : xx1∈intrinsic h
  mxx2 : xx2∈intrinsic h
  mxx3 : xx3∈intrinsic h
  myy2 : yy2∈intrinsic h
  myy3 : yy3∈intrinsic h
  mtt : tt∈intrinsic h
  mww : ww∈intrinsic h
  mjj : jj∈intrinsic h
  duu : η*δ uu=-uu*wwd*η^2 - uu*xx1 + vv
  dvv : η*δ vv=-2*vv*wwd*η^2 - 2*vv*xx1 + yy2
  dxx1 : η*δ xx1=-2*wwd*xx1*η^2 - 2*xx1^2 + xx2
  dxx2 : η*δ xx2=-3*wwd*xx2*η^2 - 3*xx1*xx2 + xx3
  dyy2 : η*δ yy2=-3*wwd*yy2*η^2 - 3*xx1*yy2 + yy3
  dtt : η*δ tt=-tt*wwd*η^2 - tt*xx1 + 2*tt
  dη : η*δ η=-wwd*η^3 - xx1*η
  dww : η*δ ww=wwd*η
  djj : η*δ jj=0

variable {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd : K}

theorem Flow.pairA (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) {x y : ResidueField O}
    (rx : Reduces O (ρ*(xx1-(-uu*vv)-η*(-tt/4 + ww/2))) x)
    (ry : Reduces O (ρ*(-tt*wwd*η^3/2 - tt*xx1*η/2 + tt*η/2 - 3*uu*vv*wwd*η^2 - 3*uu*vv*xx1 + uu*yy2 + vv^2 + ww*wwd*η^3/2 + ww*xx1*η/2 - 2*wwd*xx1*η^2 - wwd*η^2/2 - 2*xx1^2 + xx2)) y) : Pair74 h O η ρ x y := by
  refine ⟨_,(sub_mem (sub_mem (f.mxx1) (mul_mem (neg_mem (f.muu)) (f.mvv))) (mul_mem (f.mη) (add_mem (div_mem (neg_mem (f.mtt)) (ofNat_mem _ 4)) (div_mem (f.mww) (ofNat_mem _ 2))))),rx,?_⟩
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have o6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have o7 : δ (7:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (7:ℂ)
  rw [mul_assoc]
  convert ry using 1
  congr 1
  simp only [div_eq_mul_inv,pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
    Derivation.leibniz_inv,smul_eq_mul,o1,o2,o4,o6,o7,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination (vv)*f.duu + (uu)*f.dvv + (1)*f.dxx1 + (η/4)*f.dtt + (tt/4 - ww/2)*f.dη + (-η/2)*f.dww

theorem Flow.pairR (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) {x y : ResidueField O}
    (rx : Reduces O (ρ*((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))) x)
    (ry : Reduces O (ρ*(jj*wwd*η^3 + jj*xx1*η + tt*wwd*η^3 + tt*xx1*η - tt*η - 4*uu^2*wwd*η^2 - 4*uu^2*xx1 - 12*uu*vv*wwd*η^2 - 12*uu*vv*xx1 + 4*uu*vv + 4*uu*yy2 - 4*vv^2*wwd*η^2 - 4*vv^2*xx1 + 4*vv^2 + 2*vv*yy2 - 7*ww*wwd*η^3/2 - 7*ww*xx1*η/2 + 7*wwd*η^2/2)) y) : Pair74 h O η ρ x y := by
  refine ⟨_,(sub_mem (sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 2) (pow_mem (f.muu) 2)) (mul_mem (mul_mem (ofNat_mem _ 4) (f.muu)) (f.mvv))) (pow_mem (f.mvv) 2)) (ofNat_mem _ 2)) (mul_mem (f.mη) (sub_mem (add_mem (f.mjj) (div_mem (f.mtt) (ofNat_mem _ 2))) (div_mem (mul_mem (ofNat_mem _ 7) (f.mww)) (ofNat_mem _ 2))))),rx,?_⟩
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have o6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have o7 : δ (7:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (7:ℂ)
  rw [mul_assoc]
  convert ry using 1
  congr 1
  simp only [div_eq_mul_inv,pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
    Derivation.leibniz_inv,smul_eq_mul,o1,o2,o4,o6,o7,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination (4*uu + 4*vv)*f.duu + (4*uu + 2*vv)*f.dvv + (-η/2)*f.dtt + (-jj - tt/2 + 7*ww/2)*f.dη + (7*η/2)*f.dww + (-η)*f.djj

theorem Flow.pairD (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) {x y : ResidueField O}
    (rx : Reduces O (ρ*(xx2-(2*uu*vv - vv^2)-η*(-tt/2 - ww/2))) x)
    (ry : Reduces O (ρ*(-tt*wwd*η^3 - tt*xx1*η + tt*η + 6*uu*vv*wwd*η^2 + 6*uu*vv*xx1 - 2*uu*yy2 - 4*vv^2*wwd*η^2 - 4*vv^2*xx1 - 2*vv^2 + 2*vv*yy2 - ww*wwd*η^3/2 - ww*xx1*η/2 - 3*wwd*xx2*η^2 + wwd*η^2/2 - 3*xx1*xx2 + xx3)) y) : Pair74 h O η ρ x y := by
  refine ⟨_,(sub_mem (sub_mem (f.mxx2) (sub_mem (mul_mem (mul_mem (ofNat_mem _ 2) (f.muu)) (f.mvv)) (pow_mem (f.mvv) 2))) (mul_mem (f.mη) (sub_mem (div_mem (neg_mem (f.mtt)) (ofNat_mem _ 2)) (div_mem (f.mww) (ofNat_mem _ 2))))),rx,?_⟩
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have o6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have o7 : δ (7:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (7:ℂ)
  rw [mul_assoc]
  convert ry using 1
  congr 1
  simp only [div_eq_mul_inv,pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
    Derivation.leibniz_inv,smul_eq_mul,o1,o2,o4,o6,o7,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination (-2*vv)*f.duu + (-2*uu + 2*vv)*f.dvv + (1)*f.dxx2 + (η/2)*f.dtt + (tt/2 + ww/2)*f.dη + (η/2)*f.dww

theorem Flow.pairH (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) {x y : ResidueField O}
    (rx : Reduces O (ρ*(yy2-(-uu*vv^2 - 2*vv)-η*(ww/2))) x)
    (ry : Reduces O (ρ*(-5*uu*vv^2*wwd*η^2 - 5*uu*vv^2*xx1 + 2*uu*vv*yy2 + vv^3 - 4*vv*wwd*η^2 - 4*vv*xx1 + ww*wwd*η^3/2 + ww*xx1*η/2 - 3*wwd*yy2*η^2 - wwd*η^2/2 - 3*xx1*yy2 + 2*yy2 + yy3)) y) : Pair74 h O η ρ x y := by
  refine ⟨_,(sub_mem (sub_mem (f.myy2) (sub_mem (mul_mem (neg_mem (f.muu)) (pow_mem (f.mvv) 2)) (mul_mem (ofNat_mem _ 2) (f.mvv)))) (mul_mem (f.mη) (div_mem (f.mww) (ofNat_mem _ 2)))),rx,?_⟩
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have o6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have o7 : δ (7:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (7:ℂ)
  rw [mul_assoc]
  convert ry using 1
  congr 1
  simp only [div_eq_mul_inv,pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
    Derivation.leibniz_inv,smul_eq_mul,o1,o2,o4,o6,o7,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination (vv^2)*f.duu + (2*uu*vv + 2)*f.dvv + (1)*f.dyy2 + (-ww/2)*f.dη + (-η/2)*f.dww

theorem Flow.pairZ (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd) {x y : ResidueField O}
    (rx : Reduces O (ρ*(η*vv)) x)
    (ry : Reduces O (ρ*(-3*vv*wwd*η^3 - 3*vv*xx1*η + yy2*η)) y) : Pair74 h O η ρ x y := by
  refine ⟨_,(mul_mem (f.mη) (f.mvv)),rx,?_⟩
  have o1 : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  have o2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have o4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have o6 : δ (6:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (6:ℂ)
  have o7 : δ (7:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (7:ℂ)
  rw [mul_assoc]
  convert ry using 1
  congr 1
  simp only [div_eq_mul_inv,pow_succ,pow_zero,map_add,map_sub,map_neg,Derivation.leibniz,
    Derivation.leibniz_inv,smul_eq_mul,o1,o2,o4,o6,o7,zero_mul,mul_zero,add_zero,zero_add]
  linear_combination (η)*f.dvv + (vv)*f.dη

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
