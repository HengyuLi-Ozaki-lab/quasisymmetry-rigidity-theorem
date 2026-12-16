import AttachAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem Limits.slope (a : Limits h O s) (co : ConstantsIn O)
    (wa : originA h s / (originE h s)^4 ∈ O)
    (rh : Tiny134 O ((originE h s)^2) (shift h s))
    (rx : Reduces O (originX h / originE h s) p) :
    p=0 ∨ p=1/4 ∨ p=1/8 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let x := originX h
  let E := originE h s
  let d := shift h s
  have ne : E≠0 := a.chart.nzE
  have wx : x^2/E^2∈O := by rw [←div_pow];exact O.pow_mem (as_member rx) 2
  have wm : x*E/E^2∈O := by
    rw [sq,mul_div_mul_right _ _ ne]
    exact as_member rx
  have we : E^2/E^2∈O := by rw [div_self (pow_ne_zero _ ne)];exact O.one_mem
  have v := a.fourth (E^2) (pow_ne_zero _ ne) wx wm we (as_member rh)
    (by rw [←pow_mul];exact wa)
  have id : cone x E d / (E^2)^2 =
      (-240)*(d/E^2)^2+(6-96*(x/E)+256*(x/E)^2)*(d/E^2)+
      (x/E)*((4*(x/E)-1)*(8*(x/E)-1)) := by
    let j := x/E
    let k := d/E^2
    have xj : x=j*E := (div_mul_cancel₀ _ ne).symm
    have dk : d=k*E^2 := (div_mul_cancel₀ _ (pow_ne_zero _ ne)).symm
    change cone x E d/(E^2)^2= -240*k^2+(6-96*j+256*j^2)*k+j*((4*j-1)*(8*j-1))
    rw [xj,dk,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ne))]
    unfold cone
    ring
  have r : Reduces O (d/E^2) 0 := rh
  have w : Reduces O (cone x E d/(E^2)^2) (p*((4*p-1)*(8*p-1))) := by
    rw [id]
    have l := (((CubicI.num O 240).neg).mul (r.pow 2)).add
      ((((CubicI.num O 6).sub ((CubicI.num O 96).mul rx)).add
        ((CubicI.num O 256).mul (rx.pow 2))).mul r)
    have u := rx.mul ((((CubicI.num O 4).mul rx).sub (Reduces.one O)).mul
      (((CubicI.num O 8).mul rx).sub (Reduces.one O)))
    convert l.add u using 1 <;> norm_num
  have e := w.unique v
  rcases mul_eq_zero.mp e with ep|ep
  · exact Or.inl ep
  rcases mul_eq_zero.mp ep with ep|ep
  · right;left;apply (eq_div_iff (by norm_num : (4:ResidueField O)≠0)).mpr
    linear_combination ep
  · right;right;apply (eq_div_iff (by norm_num : (8:ResidueField O)≠0)).mpr
    linear_combination ep

end QSR.Integration.Ord.AxisField.Lower.OriginAG
