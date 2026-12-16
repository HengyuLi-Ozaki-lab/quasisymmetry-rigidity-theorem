import SelectAJ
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


theorem package {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj : K} {w t j : ResidueField O}
    (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0)
    (ru : Reduces O uu 1) (rv : Reduces O vv 0)
    (rp : Reduces O xx1 0) (rd : Reduces O xx2 0) (rf : Reduces O xx3 0)
    (rh : Reduces O yy2 0) (rg : Reduces O yy3 0)
    (rt : Reduces O tt t) (rw₀ : Reduces O ww w) (rj : Reduces O jj j) :
    ∃ (ρ : K) (A R D H F G Z E : ResidueField O),
      Reduces O (ρ*η^2) E ∧
      Reduces O (jj + tt/2 - 7*ww/2) (j + t/2 - 7*w/2) ∧
      Reduces O (ρ*((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))) R ∧
      Quad O η ρ uu (uu) (0) (1) (0) (1) (0) (E*j/4 + E*t/8 - 7*E*w/8 - Z) (0) (0) ∧
      Quad O η ρ vv (vv) (0) (0) (0) (0) (0) (Z) (0) (0) ∧
      Quad O η ρ xx1 (-uu*vv) (-tt/4 + ww/2) (0) (-tt/4 + ww/2) (0) (-t/4 + w/2) (-Z) (0) (A) ∧
      Quad O η ρ xx2 (2*uu*vv - vv^2) (-tt/2 - ww/2) (0) (-tt/2 - ww/2) (0) (-t/2 - w/2) (2*Z) (0) (D) ∧
      Quad O η ρ xx3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-tt + ww) (0) (-tt + ww) (0) (-t + w) (-4*Z) (0) (F) ∧
      Quad O η ρ yy2 (-uu*vv^2 - 2*vv) (ww/2) (0) (ww/2) (0) (w/2) (-2*Z) (0) (H) ∧
      Quad O η ρ yy3 (8*uu*vv^2 - vv^3 + 4*vv) (-ww) (0) (-ww) (0) (-w) (4*Z) (0) (G) ∧
      Quad O η ρ η (0) (1) (0) (1) (0) (1) (0) (0) (0) ∧
      (A=0 → R=0 → D=0 → H=0 → F=0 → G=0 → Z=0 → E=0 → False) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have rs := (rj.add (rt.div n2 two_ne_zero)).sub ((n7.mul rw₀).div n2 two_ne_zero)
  let pA := (xx1-(-uu*vv)-η*(-tt/4 + ww/2))
  let pR := ((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))
  let pD := (xx2-(2*uu*vv - vv^2)-η*(-tt/2 - ww/2))
  let pH := (yy2-(-uu*vv^2 - 2*vv)-η*(ww/2))
  let pF := (xx3-(-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2)-η*(-tt + ww))
  let pG := (yy3-(8*uu*vv^2 - vv^3 + 4*vv)-η*(-ww))

  obtain ⟨ρ,A,R,D,H,F,G,Z,E,rA,rR,rD,rH,rF,rG,rZ,rE,bad⟩ :=
    select (O:=O) (x0:=pA) (x1:=pR) (x2:=pD) (x3:=pH) (x4:=pF) (x5:=pG)
      (x6:=η*vv) (pow_ne_zero 2 ne)
  obtain ⟨lu,lv⟩ := slopeU co rE re rs rR rZ ru rv
  have k2 := num O (ρ*η) 2
  have k4 := num O (ρ*η) 4
  have k6 := num O (ρ*η) 6
  have k8 := num O (ρ*η) 8
  simp only [Nat.cast_ofNat] at k2 k4 k6 k8
  have p := (lu.neg.mul lv)
  have d := ((k2.mul lu).mul lv).sub (lv.pow 2)
  have f := ((((k2.neg.mul (lu.pow 2)).mul (lv.pow 2)).add (lu.mul (lv.pow 3))).sub
      ((k4.mul lu).mul lv)).add (k6.mul (lv.pow 2))
  have h := ((lu.neg.mul (lv.pow 2)).sub (k2.mul lv))
  have g := (((k8.mul lu).mul (lv.pow 2)).sub (lv.pow 3)).add (k4.mul lv)
  have mt := rt.neg.div n4 (by norm_num)
  have wt := rw₀.div n2 two_ne_zero
  refine ⟨ρ,A,R,D,H,F,G,Z,E,rE,rs,rR,Quad.leading lu,Quad.leading lv,
    ⟨rp,?_,fixed _ (mt.add wt),rA⟩,
    ⟨rd,?_,fixed _ ((rt.neg.div n2 two_ne_zero).sub wt),rD⟩,
    ⟨rf,?_,fixed _ (rt.neg.add rw₀),rF⟩,
    ⟨rh,?_,fixed _ wt,rH⟩,
    ⟨rg,?_,fixed _ rw₀.neg,rG⟩,
    ⟨re,fixed _ (Reduces.zero O),fixed _ (Reduces.one O),?_⟩,bad⟩
  · convert p using 1 <;> ring
  · convert d using 1 <;> push_cast <;> ring
  · convert f using 1 <;> push_cast <;> ring
  · convert h using 1 <;> push_cast <;> ring
  · convert g using 1 <;> push_cast <;> ring
  · rw [sub_zero,mul_one,sub_self,mul_zero]
    exact Reduces.zero O

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
