import Station2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 85000

noncomputable def tanB2g {F : Type} [Field F] (p m t : F) : F :=
    m^2*t
    +2*m*p^2
    -m*p*t
    -4*m*p
    +4*m*t
    -16*m
    -2*p^3
    -10*p*t
    +24*p
    +2*t^2
    -32*t
    +32

noncomputable def tanC2g {F : Type} [Field F] (p m t : F) : F :=
    -m^3*t
    +6*m^2*p^2
    +3*m^2*p*t
    -12*m^2*p
    +22*m^2*t
    -48*m^2
    -2*m*p^3
    -2*m*p^2*t
    -12*m*p^2
    -16*m*p*t
    -48*m*p
    -48*m*t
    -64*m
    -4*p^4
    +4*p^3
    -32*p^2*t
    +144*p^2
    -188*p*t
    +400*p
    -272*t
    +320

noncomputable def tanD2g {F : Type} [Field F] (p m t : F) : F :=
    5*m^4*t
    -30*m^3*p^2
    -7*m^3*p*t
    +60*m^3*p
    -140*m^3*t
    +240*m^3
    -6*m^2*p^3
    -14*m^2*p^2*t
    +64*m^2*p^2
    +106*m^2*p*t
    -152*m^2*p
    +692*m^2*t
    -608*m^2
    +4*m*p^4
    +16*m*p^3*t
    +160*m*p^3
    +52*m*p^2*t
    +360*m*p^2
    +300*m*p*t
    -1264*m*p
    +496*m*t
    -2752*m
    +32*p^5
    -88*p^4
    +224*p^3*t
    -1000*p^3
    +768*p^2*t
    -416*p^2
    -1512*p*t
    +4960*p
    -5216*t
    +6016

noncomputable def tanH2g {F : Type} [Field F] (p m : F) : F :=
    8*m^5*p
    -32*m^5
    -16*m^4*p^2
    -104*m^4*p
    +576*m^4
    +8*m^3*p^3
    -64*m^3*p^2
    +448*m^3*p
    +832*m^3
    +168*m^2*p^3
    +752*m^2*p^2
    -64*m^2*p
    -4096*m^2
    +16*m*p^4
    -656*m*p^3
    -4320*m*p^2
    -10816*m*p
    -11008*m
    +16*p^5
    -512*p^4
    -5120*p^3
    -17152*p^2
    -24832*p
    -13312

noncomputable def tanK2g {F : Type} [Field F] (p m : F) : F :=
    -32*m^3*p^2
    +336*m^3*p
    -256*m^3
    +32*m^2*p^3
    -368*m^2*p^2
    -2080*m^2*p
    -1280*m^2
    -32*m*p^3
    -928*m*p^2
    -2944*m*p
    -512*m
    -64*p^4
    -128*p^3
    +768*p^2
    +2560*p
    +2048

noncomputable def tanR2g {F : Type} [Field F] (p m : F) : F :=
    16*m^5*p^5
    -512*m^5*p^4
    -5120*m^5*p^3
    -17152*m^5*p^2
    -24832*m^5*p
    -13312*m^5
    +16*m^4*p^4
    -656*m^4*p^3
    -4320*m^4*p^2
    -10816*m^4*p
    -11008*m^4
    +168*m^3*p^3
    +752*m^3*p^2
    -64*m^3*p
    -4096*m^3
    +8*m^2*p^3
    -64*m^2*p^2
    +448*m^2*p
    +832*m^2
    -16*m*p^2
    -104*m*p
    +576*m
    +8*p
    -32

theorem tan_elim2g {F : Type} [Field F] {p m t : F} (b : tanB2g p m t=0)
    (c : tanC2g p m t=0) (d : tanD2g p m t=0) : (p+2)*(m-p-2)*(m-2*p-4)*tanH2g p m=0 ∧ (p+2)*(m-p-2)*(m-2*p-4)*tanK2g p m=0 := by
  unfold tanB2g at b
  unfold tanC2g at c
  unfold tanD2g at d
  unfold tanH2g tanK2g
  constructor
  · linear_combination (-m^3
    +3*m^2*p
    +22*m^2
    -2*m*p^2
    -16*m*p
    -48*m
    -32*p^2
    -188*p
    -272)^2*b-(-m^5
    +4*m^4*p
    +18*m^4
    -5*m^3*p^2
    -16*m^3*p
    -2*m^3*t
    +72*m^3
    +2*m^2*p^3
    -66*m^2*p^2
    +6*m^2*p*t
    -496*m^2*p
    +44*m^2*t
    -1072*m^2
    +56*m*p^3
    -4*m*p^2*t
    +308*m*p^2
    -32*m*p*t
    +608*m*p
    -96*m*t
    +576*m
    +8*p^4
    +312*p^3
    -64*p^2*t
    +2616*p^2
    -376*p*t
    +7936*p
    -544*t
    +8064)*c
  · linear_combination (-m^3
    +3*m^2*p
    +22*m^2
    -2*m*p^2
    -16*m*p
    -48*m
    -32*p^2
    -188*p
    -272)*d-(5*m^4
    -7*m^3*p
    -140*m^3
    -14*m^2*p^2
    +106*m^2*p
    +692*m^2
    +16*m*p^3
    +52*m*p^2
    +300*m*p
    +496*m
    +224*p^3
    +768*p^2
    -1512*p
    -5216)*c

theorem tan_rev2g {F : Type} [Field F] {p m : F} (nz : m≠0) (b : tanH2g p m=0) :
    tanR2g p m⁻¹=0 := by
  unfold tanR2g
  unfold tanH2g at b
  let x := m⁻¹
  have inv : m*x-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nz)
  linear_combination x^5*b + (-8*m^4*p*x^4
    +32*m^4*x^4
    +16*m^3*p^2*x^4
    +104*m^3*p*x^4
    -8*m^3*p*x^3
    -576*m^3*x^4
    +32*m^3*x^3
    -8*m^2*p^3*x^4
    +64*m^2*p^2*x^4
    +16*m^2*p^2*x^3
    -448*m^2*p*x^4
    +104*m^2*p*x^3
    -8*m^2*p*x^2
    -832*m^2*x^4
    -576*m^2*x^3
    +32*m^2*x^2
    -168*m*p^3*x^4
    -8*m*p^3*x^3
    -752*m*p^2*x^4
    +64*m*p^2*x^3
    +16*m*p^2*x^2
    +64*m*p*x^4
    -448*m*p*x^3
    +104*m*p*x^2
    -8*m*p*x
    +4096*m*x^4
    -832*m*x^3
    -576*m*x^2
    +32*m*x
    -16*p^4*x^4
    +656*p^3*x^4
    -168*p^3*x^3
    -8*p^3*x^2
    +4320*p^2*x^4
    -752*p^2*x^3
    +64*p^2*x^2
    +16*p^2*x
    +10816*p*x^4
    +64*p*x^3
    -448*p*x^2
    +104*p*x
    -8*p
    +11008*x^4
    +4096*x^3
    -832*x^2
    -576*x
    +32)*inv

theorem tan_bez2g {F : Type} [Field F] [CharZero F] {m : F}
    (h : tanH2g 0 m=0) (k : tanK2g 0 m=0) : False := by
  unfold tanH2g at h
  unfold tanK2g at k
  apply (show (498401280:F) ≠ 0 by norm_num)
  linear_combination (19592*m^2
    +54008*m
    -92032)*h+(-2449*m^4
    +49576*m^3
    -46286*m^2
    -232332*m
    -354848)*k

end QSR.Integration.Ord.AxisField.Lower
