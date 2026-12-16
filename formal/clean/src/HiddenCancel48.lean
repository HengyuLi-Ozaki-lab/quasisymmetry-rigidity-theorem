import Hidden48

/-! Exact fixed-first-layer cancellation in the combination B. The leading
derivative acts on the four-term expression for G with the two parameters
and k fixed. The final identity is polynomial after denominators clear. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
set_option maxHeartbeats 1200000
variable {F : Type} [Field F]

namespace Hidden
variable (z : Hidden F)

noncomputable def DG : F :=
  2*(z.k^6*z.j2*z.j5+3*z.k^6*z.j3*z.j4+4*z.k2*z.k5+12*z.k3*z.k4)/(z.a*z.k^4)

noncomputable def B5 : F :=
  inner2 z.u z.u*z.DG + 6*inner2 z.u z.v*z.G -
    1/z.k^2*(inner2 z.u z.v*z.D2P +
      (3*inner2 z.u z.w+2*inner2 z.v z.v)*z.DP - 6*inner2 z.v z.w*z.P) -
    2/(z.a*z.k^2)*(wedge2 z.u z.v*z.DHt + 3*wedge2 z.u z.w*z.Ht)

theorem dg_symbol : z.DG = 2/(z.a*z.k^4)*hidden1 z.v z.w z.p z.q := by
  simp only [DG,hidden1,inner2,v,w,p,q]
  ring

end Hidden

variable [CharZero F] (z : Hidden F) (ha : z.a ≠ 0) (hk : z.k ≠ 0)
include ha hk

theorem hidden_cancel : z.B5 = 0 := by
  obtain ⟨r,h,_,g⟩ := hidden_symbols z ha hk
  obtain ⟨dr,ddr,dh⟩ := hidden_rates z ha hk
  unfold Hidden.B5
  rw [r,h,g,dr,ddr,dh,z.dg_symbol]
  field_simp (config := {maxDischargeDepth := 60})
  linear_combination (2*z.a^2*z.k^8) * hidden_balance z.u z.v z.w z.p z.q

theorem hidden_dg {A : Type} [CommRing A] [Algebra A F] (d : Derivation A F F)
    (fixed : d (2/(z.a*z.k^4)) = 0)
    (hu : next2 d z.u = z.v) (hv : next2 d z.v = z.w)
    (hw : next2 d z.w = z.p) (hp : next2 d z.p = z.q) :
    d z.G = z.DG := by
  rw [hidden_four z ha hk,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    fixed,mul_zero,add_zero,(leading_derivatives d hu hv hw hp).2.2.2,z.dg_symbol]

end QSR.Integration.Ord.AxisField.Fast
