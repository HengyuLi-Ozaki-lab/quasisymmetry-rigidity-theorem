import ValueTe
import ConstantsTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


open FastGe FastGf
variable {r : Remaining}

open FastGe.Up

variable {ρ E ξ : ℂ}


variable {β η Uc Vc : ℝ}

def dataTwo (m : Mark Ω B Ψ) (r : Remaining) (β η Uc Vc : ℝ) : Prop :=
  Uc= -(91*tbB m r+28*(m.b*m.lam)-356)/504 ∧
  Vc= -(35*tbB m r+28*(m.b*m.lam)-76)/112 ∧
  β*(m.b/m.a)= -2*(2*Uc/(2/3-2)-m.b*m.lam-4*(2/3)*(-1)/(2/3-2)^2-2*Vc)/(1-2/3) ∧
  η=2/3/2+(2/3-2)*Uc/(2*(-1))

def dataSeven (m : Mark Ω B Ψ) (r : Remaining) (β η Uc Vc : ℝ) : Prop :=
  Uc= -(1027091*tbB m r-147600*(m.b*m.lam)+1737884)/58791950 ∧
  Vc= (2606288*tbB m r-8141575*(m.b*m.lam)-3386464)/58791950 ∧
  β*(m.b/m.a)= -2*(2*Uc/(7/16-2)-m.b*m.lam-4*(7/16)*(1/32)/(7/16-2)^2-2*Vc)/(1-7/16) ∧
  η=7/16/2+(7/16-2)*Uc/(2*(1/32))

theorem chooseTwo (m : Mark Ω B Ψ) (r : Remaining) :
    ∃ β η Uc Vc, dataTwo m r β η Uc Vc := by
  let Uc := -(91*tbB m r+28*(m.b*m.lam)-356)/504
  let Vc := -(35*tbB m r+28*(m.b*m.lam)-76)/112
  have h := div_ne_zero (right_ne_zero_of_mul m.laws.elliptic.ne') m.a_ne
  exact ⟨(-2*(2*Uc/(2/3-2)-m.b*m.lam-4*(2/3)*(-1)/(2/3-2)^2-2*Vc)/(1-2/3))/(m.b/m.a),2/3/2+(2/3-2)*Uc/(2*(-1)),Uc,Vc,rfl,rfl,div_mul_cancel₀ _ h,rfl⟩

theorem twoPair (s : Two h r O w x t) (rows : FieldRows h r) (d : dataTwo m r β η Uc Vc) :
    PairTe h O (2/3) ((-9)*m.a^2) β η := by
  obtain ⟨U,V₀,g,vu,vv⟩ := twoValues s rows
  rw [←d.1] at vu
  rw [←d.2.1] at vv
  have sc : x=((2/3:ℝ):ℂ)*w := by push_cast;exact s.scale
  have ng (q : ℚ) (p : 0<q) (b : q<1) : -(q:ℂ)*x≠x-2*w := by
    rw [s.scale,←mul_assoc,←sub_mul]
    apply mt (mul_right_cancel₀ s.nw)
    have hq : (-q*(2/3):ℚ)≠(2/3)-2 := by linarith
    have eq := (show Function.Injective (fun q : ℚ => (q : ℂ)) from Rat.cast_injective).ne hq
    push_cast at eq
    exact eq
  have nj (q : ℚ) (p : 0<q) (b : q<1) : -(q:ℂ)*x≠2*x-2*w := by
    rw [s.scale,←mul_assoc,←mul_assoc,←sub_mul]
    apply mt (mul_right_cancel₀ s.nw)
    have hq : (-q*(2/3):ℚ)≠2*(2/3)-2 := by linarith
    have eq := (show Function.Injective (fun q : ℚ => (q : ℂ)) from Rat.cast_injective).ne hq
    push_cast at eq
    exact eq
  obtain ⟨u,v⟩ := twoSecond s rows (g.first ng) g.ru g.rv
  exact analyticTe (E:=-1) g sc s.nw s.nt (by norm_num) (by norm_num)
    (by push_cast;exact s.e) vu vv (by norm_num) d.2.2.1 d.2.2.2 ng nj u v

theorem chooseSeven (m : Mark Ω B Ψ) (r : Remaining) :
    ∃ β η Uc Vc, dataSeven m r β η Uc Vc := by
  let Uc := -(1027091*tbB m r-147600*(m.b*m.lam)+1737884)/58791950
  let Vc := (2606288*tbB m r-8141575*(m.b*m.lam)-3386464)/58791950
  have h := div_ne_zero (right_ne_zero_of_mul m.laws.elliptic.ne') m.a_ne
  exact ⟨(-2*(2*Uc/(7/16-2)-m.b*m.lam-4*(7/16)*(1/32)/(7/16-2)^2-2*Vc)/(1-7/16))/(m.b/m.a),7/16/2+(7/16-2)*Uc/(2*(1/32)),Uc,Vc,rfl,rfl,div_mul_cancel₀ _ h,rfl⟩

theorem sevenPair (s : Seven h r O w x t) (rows : FieldRows h r) (d : dataSeven m r β η Uc Vc) :
    PairTe h O (7/16) ((128/625)*m.a^2) β η := by
  obtain ⟨U,V₀,g,vu,vv⟩ := sevenValues s rows
  rw [←d.1] at vu
  rw [←d.2.1] at vv
  have sc : x=((7/16:ℝ):ℂ)*w := by push_cast;exact s.scale
  have ng (q : ℚ) (p : 0<q) (b : q<1) : -(q:ℂ)*x≠x-2*w := by
    rw [s.scale,←mul_assoc,←sub_mul]
    apply mt (mul_right_cancel₀ s.nw)
    have hq : (-q*(7/16):ℚ)≠(7/16)-2 := by linarith
    have eq := (show Function.Injective (fun q : ℚ => (q : ℂ)) from Rat.cast_injective).ne hq
    push_cast at eq
    exact eq
  have nj (q : ℚ) (p : 0<q) (b : q<1) : -(q:ℂ)*x≠2*x-2*w := by
    rw [s.scale,←mul_assoc,←mul_assoc,←sub_mul]
    apply mt (mul_right_cancel₀ s.nw)
    have hq : (-q*(7/16):ℚ)≠2*(7/16)-2 := by linarith
    have eq := (show Function.Injective (fun q : ℚ => (q : ℂ)) from Rat.cast_injective).ne hq
    push_cast at eq
    exact eq
  obtain ⟨u,v⟩ := sevenSecond s rows (g.first ng) g.ru g.rv
  exact analyticTe (E:=1/32) g sc s.nw s.nt (by norm_num) (by norm_num)
    (by push_cast;exact s.e) vu vv (by norm_num) d.2.2.1 d.2.2.2 ng nj u v

end QSR.Integration.Ord.AxisField.Lower.FastTc
