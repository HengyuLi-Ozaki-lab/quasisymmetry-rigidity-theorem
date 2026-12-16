import RemainderBase114
import CheckP114
import CheckH114
import CheckG114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 63000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem remainder114 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    E ≠ 0 → Reduces O G 0 →
    Small106 h r O η E 1 (read55 h r topP106+read55 h r lowP109+read55 h r linP114) ∧
    Small106 h r O η E 2 (read55 h r topH106+read55 h r lowH109+read55 h r linH114) ∧
    Small106 h r O η E 3 (read55 h r topG106+read55 h r lowG109+read55 h r linG114) := by
  intro a A Z J ρ E G D I ne rg
  obtain ⟨se,nd⟩ := ratio114 h r chart ne rg
  have nb := chart.2.2.1
  have hb := chart.2.2.2.2.2.1
  have slots := slots81 h r co st tan hw hu nx hb nb
  have add (x y : Term55) : read55 h r (.add x y)=read55 h r x+read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y)=read55 h r x-read55 h r y := rfl
  have nD : disc94 h r ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,fac,nZ,nJ,_⟩ := chart
    rw [← fac]
    exact mul_ne_zero nZ nJ
  have pair (n j l : ℕ) (wed : Bool) (q : Term55)
      (le : j+l+1 ≤ n) (test : check81 4 (n-1-(j+l)) (runCode q) = true) :
      Small106 h r O η E n (read55 h r (.mul q (pair97 wed j l))) :=
    small_pair114 h r n j l le (inv_ne_zero (inc_ne (curvature_nonzero h))) se
      (low81 h r co st sm slots 4 (n-1-(j+l)) q test) (pairs97 h r chart wed j l)
  obtain ⟨zh,zg⟩ := raw101 h r rows
  refine ⟨?_,?_,?_⟩
  · have qp : Small106 h r O η E 1 (read55 h r quadP114) :=
      pair 1 0 0 false qP114_0 (by decide) okqP114_0
    have zp := check_equal h r rem100 (.add linP114 quadP114) checkP114
    rw [rem100,sub,sub,sub,(rows84 h r rows).1,add] at zp
    change 0 - read55 h r drive100 - read55 h r (.mul outer100 (pair97 false 0 0)) -
      read55 h r (.mul area100 (pair97 true 0 1)) = _ at zp
    have z : read55 h r topP106+read55 h r lowP109+read55 h r linP114+
        read55 h r quadP114=0 := by
      rw [topP106,lowP109,add]
      linear_combination -zp
    refine out106 h r ?_ qp
    rw [z]
    unfold Small106
    rw [mul_zero,zero_div,zero_div]
    exact Reduces.zero O
  · have qh : Small106 h r O η E 2 (read55 h r quadH114) := by
      rw [quadH114,add,add]
      exact small_add106 h r (pair 2 0 0 false qH114_0 (by decide) okqH114_0)
        (small_add106 h r (pair 2 0 1 false qH114_1 (by decide) okqH114_1)
          (pair 2 0 1 true qH114_2 (by decide) okqH114_2))
    have lo := bound106 h r co st sm slots 8 0
      (.sub (.sub (.sub raw101H (.add face97H diffH101)) rest101H)
        (.add linH114 quadH114)) checkH114
    refine out106 h r ?_ qh
    apply small_raw114 h r 0 se nd ne nD lo
    rw [sub,sub,sub,zh]
    simp only [topH106,lowH109,rest101H,add]
    ring
  · have qg : Small106 h r O η E 3 (read55 h r quadG114) := by
      simp only [quadG114,add]
      exact small_add106 h r
        (small_add106 h r (pair 3 0 0 false qG114_0 (by decide) okqG114_0)
          (pair 3 0 1 false qG114_1 (by decide) okqG114_1))
        (small_add106 h r (pair 3 0 2 false qG114_2 (by decide) okqG114_2)
          (small_add106 h r (pair 3 0 2 true qG114_3 (by decide) okqG114_3)
            (pair 3 1 1 false qG114_4 (by decide) okqG114_4)))
    have lo := bound106 h r co st sm slots 8 1
      (.sub (.sub (.sub raw101G (.add face97G diffG101)) rest101G)
        (.add linG114 quadG114)) checkG114
    refine out106 h r ?_ qg
    apply small_raw114 h r 1 se nd ne nD lo
    rw [sub,sub,sub,zg]
    simp only [topG106,lowG109,rest101G,add]
    ring

end QSR.Integration.Ord.AxisField.Lower
