import SecAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


variable {F : Type} [_root_.Field F]
noncomputable def rx (z I T W L X Y r P V D M Q G : F) :=
  60*D*I - 26*D + 16*I^3*T*V + 96*I^2*M*r^2*z^2 - 12*I^2*M*r*z^2 + 48*I^2*M*r*z - 6*I^2*M*z + 8*I^2*P*T + 6*I^2*T*V - 16*I^2*T - 60*I^2*V*W + 384*I^2*X*r^3*z^4 - 48*I^2*X*r^2*z^4 + 192*I^2*X*r^2*z^3 - 24*I^2*X*r*z^3 + 6*I*P*T - 12*I*T + 192*L*P - 384*L - 24*M*r^2 + 6*M*r - 2*P*T + 4*P*X + 4*T - 96*X*r^3*z^2 + 24*X*r^2*z^2 + 4*Y
noncomputable def rx0 (z I T W L X Y : F) :=
  -16*I^3*T*z^2 + 32*I^3*T*z + 768*I^2*L*z^2 + 48*I^2*T*z - 32*I^2*T - 24*I*T - 768*L + 8*T - 8*X + 4*Y

theorem rx_eq0 [CharZero F] (z T W L J : F) (nz : z≠0) :
    rx0 z z⁻¹ T W L (ax z T W L J) (ay z T W L J) = 0 := by
  unfold rx0 ax
  try unfold ay
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (-16*z⁻¹^2*T*z + 32*z⁻¹^2*T + 768*z⁻¹*L*z + 32*z⁻¹*T + 768*L) * mul_inv_cancel₀ nz
noncomputable def rx1 (z I T W L X Y : F) :=
  -32*I^3*T*z^2 + 4320*I^2*L*z^3 - 6144*I^2*L*z^2 + 6*I^2*T*z^3 + 72*I^2*T*z^2 - 192*I^2*T*z - 288*I^2*W*z^3 + 840*I^2*W*z^2 - 960*I^2*W*z - 24*I^2*X*z^3 - 36*I*T*z - 1920*L*z + 6*T*z - 36*T + 60*W*z - 120*W - 24*X*z

theorem rx_eq1 [CharZero F] (z T W L J : F) (nz : z≠0) :
    rx1 z z⁻¹ T W L (ax z T W L J) (ay z T W L J) = 4*da z T W L J := by
  unfold rx1 ax da
  try unfold ay
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (-48*z⁻¹^3*T*z^2 - 80*z⁻¹^2*T*z + z⁻¹^2*z^2*(-36*T + 360*W) + z⁻¹*z^2*(48*J + 4896*L + 18*T - 444*W) + z⁻¹*z*(-6144*L + 36*T + 1200*W) + z⁻¹*(-320*T - 960*W) + 36*T + 120*W + z*(-48*J + 1344*L - 18*T + 96*W)) * mul_inv_cancel₀ nz
noncomputable def ry (z I T W L X Y r P V D M Q G : F) :=
  120*D*I - 52*D - G + 32*I^3*T*V - 96*I^2*M*r^2*z^3 + 192*I^2*M*r^2*z^2 - 72*I^2*M*r*z^2 + 96*I^2*M*r*z - 12*I^2*M*z + 16*I^2*P*T + 4*I^2*T*V - 32*I^2*T - 120*I^2*V*W - 384*I^2*X*r^3*z^5 + 768*I^2*X*r^3*z^4 - 288*I^2*X*r^2*z^4 + 384*I^2*X*r^2*z^3 - 48*I^2*X*r*z^3 + 4*I*P*T - 8*I*T + 384*L*P - 768*L + 48*M*r^2*z - 48*M*r^2 + 12*M*r - 12*P*T + 4*P*Y + Q + 24*T + 192*X*r^3*z^3 - 192*X*r^3*z^2 + 48*X*r^2*z^2
noncomputable def ry0 (z I T W L X Y : F) :=
  -32*I^3*T*z^2 + 64*I^3*T*z + 1536*I^2*L*z^2 + 8*I^2*T*z^2 + 80*I^2*T*z - 64*I^2*T - 16*I*T - 1536*L - 8*T*z + 16*T + 8*X*z - 32*X - 4*Y*z + 16*Y

theorem ry_eq0 [CharZero F] (z T W L J : F) (nz : z≠0) :
    ry0 z z⁻¹ T W L (ax z T W L J) (ay z T W L J) = 0 := by
  unfold ry0 ax
  try unfold ay
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (-32*z⁻¹^2*T*z + 64*z⁻¹^2*T + 48*z⁻¹*T + z⁻¹*z*(1536*L + 8*T) + 1536*L + 16*T) * mul_inv_cancel₀ nz
noncomputable def ry1 (z I T W L X Y : F) :=
  -64*I^3*T*z^2 + 14784*I^2*L*z^3 - 12288*I^2*L*z^2 + 60*I^2*T*z^3 + 448*I^2*T*z^2 - 384*I^2*T*z - 1056*I^2*W*z^3 + 2640*I^2*W*z^2 - 1920*I^2*W*z - 48*I^2*X*z^3 - 24*I*T*z + 192*L*z^2 - 3840*L*z - T*z^2 - 48*T*z - 192*T + 104*W*z^2 + 240*W*z - 240*W + 32*X*z^2 - 192*X*z + 4*Y*z^2 + 72*Y*z

theorem ry_eq1 [CharZero F] (z T W L J : F) (nz : z≠0) :
    ry1 z z⁻¹ T W L (ax z T W L J) (ay z T W L J) = 4*db z T W L J := by
  unfold ry1 ax db
  try unfold ay
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (-96*z⁻¹^3*T*z^2 - 160*z⁻¹^2*T*z + z⁻¹^2*z^2*(-72*T + 720*W) + z⁻¹*z^2*(96*J + 15936*L + 84*T - 1368*W) + z⁻¹*z*(-12288*L + 456*T + 3360*W) + z⁻¹*(-640*T - 1920*W) + 192*T + 240*W + z^2*(80*J + 768*L + 29*T - 364*W) + z*(-96*J + 2688*L + 168*T + 72*W)) * mul_inv_cancel₀ nz
noncomputable def rc (z I T W L X Y r P V D M Q G : F) :=
  -6*I^2*M*r^3*z - 3*I^2*M*r^2 - 24*I^2*X*r^4*z^3 - 12*I^2*X*r^3*z^2
noncomputable def rc0 (z I T W L X Y : F) :=
  0
noncomputable def rc1 (z I T W L X Y : F) :=
  0

theorem oz [CharZero F] (z T W L J : F) (nz : z≠0) :
    bu z T W L J-secB0 z (ax z T W L J) (ay z T W L J) = 0 := by
  unfold bu secB0 ax ay
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (96*z⁻¹*T + 8*T*z + 120*T - 720*W) * mul_inv_cancel₀ nz

theorem ot [CharZero F] (z T W L J H : F) (nz : z≠0) :
    bx z T W L J H-secB1 z (ax z T W L J) (ay z T W L J) = -ob z T W L J H := by
  unfold bx secB1 ax ay ob
  simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]
  linear_combination (80*z⁻¹*T*z^2 + 576*z⁻¹*T*z + 1056*T + z^2*(52*T - 600*W) + z*(576*T - 4320*W)) * mul_inv_cancel₀ nz
end QSR.Integration.Ord.AxisField.Lower.MixedAK
