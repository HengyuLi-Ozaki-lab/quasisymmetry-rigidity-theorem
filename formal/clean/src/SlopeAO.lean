import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {p z y X Y T W L J r : K}
theorem slope (hz : Near O η z z) (hr : Near O η r 0) (hp : Near O η p (-2))
    (hy : Near O η y 0) (hX : Near O η X X) (hY : Near O η Y Y)
    (he : Near O η η 0) :
    Near O η (secB z r p y X Y η) (secB z 0 (-2) 0 X Y 0) := by
  unfold secB
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((Near.nat O η 8).neg).mul (hX.pow 4)).mul (he.pow 3)).add ((((Near.nat O η 32).mul (hX.pow 3)).mul (he.pow 2)).mul hp)).sub (((((Near.nat O η 4).mul (hX.pow 3)).mul (he.pow 2)).mul hr).mul (hz.pow 2))).sub ((((Near.nat O η 4).mul (hX.pow 3)).mul (he.pow 2)).mul hz)).sub (((Near.nat O η 16).mul (hX.pow 3)).mul (he.pow 2))).add ((((Near.nat O η 16).mul (hX.pow 2)).mul hY).mul (he.pow 2))).sub ((((Near.nat O η 48).mul (hX.pow 2)).mul he).mul (hp.pow 2))).add ((((((Near.nat O η 12).mul (hX.pow 2)).mul he).mul hp).mul hr).mul (hz.pow 2))).add (((((Near.nat O η 12).mul (hX.pow 2)).mul he).mul hp).mul hz)).add ((((Near.nat O η 48).mul (hX.pow 2)).mul he).mul hp)).add (((((Near.nat O η 4).mul (hX.pow 2)).mul he).mul hr).mul (hz.pow 3))).add (((((Near.nat O η 16).mul (hX.pow 2)).mul he).mul hr).mul (hz.pow 2))).sub ((((Near.nat O η 16).mul (hX.pow 2)).mul he).mul hy)).sub ((((Near.nat O η 4).mul (hX.pow 2)).mul he).mul (hz.pow 2))).sub ((((Near.nat O η 16).mul (hX.pow 2)).mul he).mul hz)).add (((Near.nat O η 176).mul (hX.pow 2)).mul he)).sub (((((Near.nat O η 32).mul hX).mul hY).mul he).mul hp)).add ((((((Near.nat O η 4).mul hX).mul hY).mul he).mul hr).mul (hz.pow 2))).add (((((Near.nat O η 4).mul hX).mul hY).mul he).mul hz)).add ((((Near.nat O η 8).mul hX).mul hY).mul he)).add (((Near.nat O η 32).mul hX).mul (hp.pow 3))).sub (((((Near.nat O η 12).mul hX).mul (hp.pow 2)).mul hr).mul (hz.pow 2))).sub ((((Near.nat O η 12).mul hX).mul (hp.pow 2)).mul hz)).sub (((Near.nat O η 48).mul hX).mul (hp.pow 2))).sub (((((Near.nat O η 8).mul hX).mul hp).mul hr).mul (hz.pow 3))).sub (((((Near.nat O η 32).mul hX).mul hp).mul hr).mul (hz.pow 2))).add ((((Near.nat O η 32).mul hX).mul hp).mul hy)).add ((((Near.nat O η 8).mul hX).mul hp).mul (hz.pow 2))).add ((((Near.nat O η 32).mul hX).mul hp).mul hz)).sub (((Near.nat O η 352).mul hX).mul hp)).sub (((((Near.nat O η 4).mul hX).mul hr).mul hy).mul (hz.pow 2))).add ((((Near.nat O η 64).mul hX).mul hr).mul (hz.pow 2))).sub ((((Near.nat O η 4).mul hX).mul hy).mul hz)).sub (((Near.nat O η 8).mul hX).mul hy)).add (((Near.nat O η 8).mul hX).mul (hz.pow 2))).add (((Near.nat O η 16).mul hX).mul hz)).sub ((Near.nat O η 160).mul hX)).sub (((Near.nat O η 8).mul (hY.pow 2)).mul he)).add (((Near.nat O η 16).mul hY).mul (hp.pow 2))).sub (((((Near.nat O η 4).mul hY).mul hp).mul hr).mul (hz.pow 2))).sub ((((Near.nat O η 4).mul hY).mul hp).mul hz)).sub (((Near.nat O η 8).mul hY).mul hp)).sub ((((Near.nat O η 4).mul hY).mul hr).mul (hz.pow 3))).add (((Near.nat O η 16).mul hY).mul hy)).add (((Near.nat O η 4).mul hY).mul (hz.pow 2))).add (((Near.nat O η 16).mul hY).mul hz)).sub ((Near.nat O η 128).mul hY))

theorem center (z T W L J : K) (nz : z≠0) :
    secB z 0 (-2) 0 (ax z T W L J) (ay z T W L J) 0 = bu z T W L J := by
  have eval (X Y : K) : secB z 0 (-2) 0 X Y 0 =
      X*(-8*z^2-96*z+96)+Y*(4*z^2+24*z-48) := by unfold secB; ring
  rw [eval]
  unfold ax ay bu
  field_simp
  ring_nf
  have ii : z^6*z⁻¹^6=1 := by rw [←mul_pow,mul_inv_cancel₀ nz,one_pow]
  linear_combination (96*J*z+1152*L*z-24*T-32*T*z-8*T*z^2+720*W-312*W*z)*ii

theorem scaled (g : Tangent69 h O η) (hr : r/η∈O) : r^3/η^2∈O := by
  have hr' := (Near.zeroOf g hr).term
  convert O.toSubring.mul_mem (O.toSubring.pow_mem hr 2) hr' using 1
  ring

theorem bTest (g : Tangent69 h O η) (hz : z∈O) (nz : z≠0) (hr : r/η∈O)
    (hp : Near O η p (-2)) (hy : Near O η y 0)
    (hX : ax z T W L J∈O) (hY : ay z T W L J∈O)
    (hb : Near O η (eqB2g p z (4*z^2*r+4*z) y/η) (bu z T W L J)) :
    let a := p+2-px z r-η*ax z T W L J
    let b := y-py z r-η*ay z T W L J
    obs z r a b/η^2∈O := by
  intro a b
  have e := slope (Near.same η hz) (Near.zeroOf g hr) hp hy (Near.same η hX) (Near.same η hY)
    (Near.zeroOf g (x:=η) (by rw [div_self g.ne];exact O.one_mem))
  rw [center z T W L J nz] at e
  have sub := O.toSubring.sub_mem hb.err e.err
  have d := diffB z r p y (ax z T W L J) (ay z T W L J) η
  have u : obs z r a b = eqB2g p z (4*z^2*r+4*z) y-η*secB z r p y (ax z T W L J) (ay z T W L J) η := by
    rw [show eqB2g p z (4*z^2*r+4*z) y = rowL z (p+2) y (4*z^2*r) by unfold rowL;rw [add_sub_cancel_right],←d,sub_sub_cancel]
    · unfold obs a b
      congr 1 <;> ring
  rw [u,sq η,←div_div,sub_div,mul_div_cancel_left₀ _ g.ne]
  convert sub using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
