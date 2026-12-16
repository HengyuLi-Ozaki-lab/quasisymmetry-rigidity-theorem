import FaceW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {co : ConstantsIn O} {v t p c q e : ResidueField O}

/-- A first integral factor of the radial observation. -/
theorem radialW2 (f : FaceW2 h O co v t p c q e) :
    let H := (putConstant co (m.a:ℂ))^2*p+(t*v)^2*c
    Pair74 h O (X h)⁻¹ 1 H ((2-3*p)*H) := by
  intro H
  have a := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (m.a:ℂ)
  have val := ((a.fixed a).times f.dp).add ((f.dz.times f.dz).times f.dc)
  rw [← pow_two,← pow_two] at val
  convert val using 1
  unfold H
  linear_combination -f.row

theorem straightW2 (g : Tangent69 h O (X h)⁻¹) (f : FaceW2 h O co v t p c q e)
    (nn : (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0) (dir : c=p) :
    e=q ∧ q=(2-3*p)*p := by
  subst c
  have eq := Pair74.unique79 g f.dc f.dp
  refine ⟨eq,?_⟩
  subst e
  apply mul_left_cancel₀ nn
  linear_combination f.row

private theorem rateStaticW2 {F : Type} [Field F] [CharZero F] {p c : F}
    (u : p*(3*p-2)=0) (v : c*(p-2+2*c)=0) :
    (p=0 ∧ (c=0 ∨ c=1)) ∨ (3*p=2 ∧ (c=0 ∨ 3*c=2)) := by
  rcases mul_eq_zero.mp u with hz|hp
  · left
    refine ⟨hz,?_⟩
    rcases mul_eq_zero.mp v with e|e
    · exact .inl e
    · right
      linear_combination e/2 - hz/2
  · right
    refine ⟨sub_eq_zero.mp hp,?_⟩
    rcases mul_eq_zero.mp v with e|e
    · exact .inl e
    · right
      linear_combination 3*e/2 - hp/2

theorem staticW2 (g : Tangent69 h O (X h)⁻¹) (f : FaceW2 h O co v t p c q e)
    (nn : (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0) (q0 : q=0) (e0 : e=0) :
    (p=0 ∧ (c=0 ∨ c=1)) ∨ (3*p=2 ∧ (c=0 ∨ 3*c=2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  subst q e
  by_cases dir : c=p
  · have z := (straightW2 h g f nn dir).2
    subst c
    apply rateStaticW2 <;> linear_combination z
  have z := mul_ne_zero f.nt f.nv
  have a := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (m.a:ℂ)
  have two : Pair74 h O (X h)⁻¹ 1 2 0 := by
    simpa only [map_ofNat] using Pair74.cst (h:=h) (η:=(X h)⁻¹) co (2:ℂ)
  have p2 := (f.dp.add (negPair74 two)).add (two.fixed f.dc)
  have c2 := f.dc.fixed (show Pair74 h O (X h)⁻¹ 1 (p-2+2*c) 0 from by
    simpa only [sub_eq_add_neg,neg_zero,zero_add] using p2)
  have p3 := f.dp.fixed (show Pair74 h O (X h)⁻¹ 1 (3*p-2) 0 from by
    simpa only [sub_eq_add_neg,neg_zero,mul_zero,zero_add,Nat.cast_ofNat] using
      (f.dp.num 3).add (negPair74 two))
  have r := ((f.dz.times f.dz).times c2).add ((a.fixed a).fixed p3)
  have r0 := r.zero g (by linear_combination f.row)
  have hc : c*(p-2+2*c)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero) (pow_ne_zero 2 z))
      (sub_ne_zero.mpr dir))
    linear_combination r0
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  apply rateStaticW2 _ hc
  apply mul_left_cancel₀ (pow_ne_zero 2 na)
  linear_combination f.row - (t*v)^2*hc

end QSR.Integration.Ord.AxisField.Lower

