import RatesAK
import ForceAK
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


variable {T W L j : K} {l j₀ i : ResidueField O}
theorem ramp (co : ConstantsIn O) (g : Tangent69 h O η) (nr : r≠0) (nn : n≠0)
    (sm : Reduces O (η/r) 0) (d : Data h O η r z x y T W L j n t w l j₀ i) :
    let E := 4*z^2*r+4*z
    let M := eqM2g (x-2) z E (η*δ z)/η
    let Q := eqQ2g (x-2) z E y (η*δ y)/η
    let B := eqB2g (x-2) z E y/η
    let X := ax z T W L j
    let Y := ay z T W L j
    let G := secQ z r (x-2) y X Y η
    Reduces O (rx z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G / r) (4*da n t w l j₀) ∧
    Reduces O (ry z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G / r) (4*db n t w l j₀) ∧
    Reduces O (rc z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G / r) 0 ∧
    Reduces O ((B-secB z r (x-2) y X Y η)/r) (-ob n t w l j₀ i) := by
  intro E M Q B X Y G
  letI : CharZero (ResidueField O) := co.characteristic
  have nz := d.rz.nonzero nn
  have hz := Wave.zero r d.rz
  have hI := Wave.zero r (d.rz.inv nn)
  have hT := Wave.zero r d.rt
  have hW := Wave.zero r d.rw
  have hL := Wave.zero r d.rl
  have hr : Wave O r r 0 0 1 := ⟨Reduces.zero O,d.rr,by rw [sub_zero,div_self nr];exact Reduces.one O⟩
  have hP := d.hx
  have hV := d.sz
  have hD := eps g nr sm d
  have hM := d.wm
  obtain ⟨hQ,hB⟩ := forcing co g nr sm d
  have he : Wave O r η 0 0 0 := ⟨Reduces.zero O,g.tiny,by rwa [sub_zero]⟩
  have two : Reduces O 2 2 := by simpa using num O 2
  have c := num O
  have main := ((((c 4).neg.mul d.rj).sub ((c 48).mul d.rl)))
  have last := ((c 4).mul d.rt).div (d.rz.pow 2) (pow_ne_zero 2 nn)
  have tail := (c 30).mul d.rw
  have hX' : Reduces O X (ax n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      (((((main.sub d.rt).add ((c 13).mul d.rw)).add
        ((((c 3).mul d.rt).sub tail).div d.rz nn)).add last).div two (by norm_num))
  have hY' : Reduces O Y (ay n t w l j₀) := by
    simpa only [Nat.cast_ofNat] using
      ((((main.sub ((c 3).mul d.rt)).add ((c 13).mul d.rw)).add ((d.rt.sub tail).div d.rz nn)).add last)
  have hX := Wave.zero r hX'
  have hY := Wave.zero r hY'
  have hG := tiltQ nr d.rr d.rz hP d.hy hX' hY' he
  refine ⟨?_,?_,?_,?_⟩
  · have u : Wave O r (rx z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G)
        (rx0 z z⁻¹ T W L X Y)
        (rx0 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀))
        (rx1 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀)) := by
      unfold rx rx0 rx1
      convert (((((((((((((((((((((((((((((Wave.nat O r 60).mul hD).mul hI).sub ((Wave.nat O r 26).mul hD)).add ((((Wave.nat O r 16).mul (hI.pow 3)).mul hT).mul hV)).add (((((Wave.nat O r 96).mul (hI.pow 2)).mul hM).mul (hr.pow 2)).mul (hz.pow 2))).sub (((((Wave.nat O r 12).mul (hI.pow 2)).mul hM).mul hr).mul (hz.pow 2))).add (((((Wave.nat O r 48).mul (hI.pow 2)).mul hM).mul hr).mul hz)).sub ((((Wave.nat O r 6).mul (hI.pow 2)).mul hM).mul hz)).add ((((Wave.nat O r 8).mul (hI.pow 2)).mul hP).mul hT)).add ((((Wave.nat O r 6).mul (hI.pow 2)).mul hT).mul hV)).sub (((Wave.nat O r 16).mul (hI.pow 2)).mul hT)).sub ((((Wave.nat O r 60).mul (hI.pow 2)).mul hV).mul hW)).add (((((Wave.nat O r 384).mul (hI.pow 2)).mul hX).mul (hr.pow 3)).mul (hz.pow 4))).sub (((((Wave.nat O r 48).mul (hI.pow 2)).mul hX).mul (hr.pow 2)).mul (hz.pow 4))).add (((((Wave.nat O r 192).mul (hI.pow 2)).mul hX).mul (hr.pow 2)).mul (hz.pow 3))).sub (((((Wave.nat O r 24).mul (hI.pow 2)).mul hX).mul hr).mul (hz.pow 3))).add ((((Wave.nat O r 6).mul hI).mul hP).mul hT)).sub (((Wave.nat O r 12).mul hI).mul hT)).add (((Wave.nat O r 192).mul hL).mul hP)).sub ((Wave.nat O r 384).mul hL)).sub (((Wave.nat O r 24).mul hM).mul (hr.pow 2))).add (((Wave.nat O r 6).mul hM).mul hr)).sub (((Wave.nat O r 2).mul hP).mul hT)).add (((Wave.nat O r 4).mul hP).mul hX)).add ((Wave.nat O r 4).mul hT)).sub ((((Wave.nat O r 96).mul hX).mul (hr.pow 3)).mul (hz.pow 2))).add ((((Wave.nat O r 24).mul hX).mul (hr.pow 2)).mul (hz.pow 2))).add ((Wave.nat O r 4).mul hY)) using 1 <;>
        dsimp only [E,M,Q,G,mu,mx,qu,qx,secQ0,secQ1] <;> norm_num <;> ring
    have a := u.slope
    dsimp only [X,Y] at a
    rw [rx_eq0 _ _ _ _ _ nz,sub_zero,rx_eq1 _ _ _ _ _ nn] at a
    exact a
  · have u : Wave O r (ry z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G)
        (ry0 z z⁻¹ T W L X Y)
        (ry0 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀))
        (ry1 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀)) := by
      unfold ry ry0 ry1
      convert ((((((((((((((((((((((((((((((((((Wave.nat O r 120).mul hD).mul hI).sub ((Wave.nat O r 52).mul hD)).sub hG).add ((((Wave.nat O r 32).mul (hI.pow 3)).mul hT).mul hV)).sub (((((Wave.nat O r 96).mul (hI.pow 2)).mul hM).mul (hr.pow 2)).mul (hz.pow 3))).add (((((Wave.nat O r 192).mul (hI.pow 2)).mul hM).mul (hr.pow 2)).mul (hz.pow 2))).sub (((((Wave.nat O r 72).mul (hI.pow 2)).mul hM).mul hr).mul (hz.pow 2))).add (((((Wave.nat O r 96).mul (hI.pow 2)).mul hM).mul hr).mul hz)).sub ((((Wave.nat O r 12).mul (hI.pow 2)).mul hM).mul hz)).add ((((Wave.nat O r 16).mul (hI.pow 2)).mul hP).mul hT)).add ((((Wave.nat O r 4).mul (hI.pow 2)).mul hT).mul hV)).sub (((Wave.nat O r 32).mul (hI.pow 2)).mul hT)).sub ((((Wave.nat O r 120).mul (hI.pow 2)).mul hV).mul hW)).sub (((((Wave.nat O r 384).mul (hI.pow 2)).mul hX).mul (hr.pow 3)).mul (hz.pow 5))).add (((((Wave.nat O r 768).mul (hI.pow 2)).mul hX).mul (hr.pow 3)).mul (hz.pow 4))).sub (((((Wave.nat O r 288).mul (hI.pow 2)).mul hX).mul (hr.pow 2)).mul (hz.pow 4))).add (((((Wave.nat O r 384).mul (hI.pow 2)).mul hX).mul (hr.pow 2)).mul (hz.pow 3))).sub (((((Wave.nat O r 48).mul (hI.pow 2)).mul hX).mul hr).mul (hz.pow 3))).add ((((Wave.nat O r 4).mul hI).mul hP).mul hT)).sub (((Wave.nat O r 8).mul hI).mul hT)).add (((Wave.nat O r 384).mul hL).mul hP)).sub ((Wave.nat O r 768).mul hL)).add ((((Wave.nat O r 48).mul hM).mul (hr.pow 2)).mul hz)).sub (((Wave.nat O r 48).mul hM).mul (hr.pow 2))).add (((Wave.nat O r 12).mul hM).mul hr)).sub (((Wave.nat O r 12).mul hP).mul hT)).add (((Wave.nat O r 4).mul hP).mul hY)).add hQ).add ((Wave.nat O r 24).mul hT)).add ((((Wave.nat O r 192).mul hX).mul (hr.pow 3)).mul (hz.pow 3))).sub ((((Wave.nat O r 192).mul hX).mul (hr.pow 3)).mul (hz.pow 2))).add ((((Wave.nat O r 48).mul hX).mul (hr.pow 2)).mul (hz.pow 2))) using 1 <;>
        dsimp only [E,M,Q,G,mu,mx,qu,qx,secQ0,secQ1] <;> norm_num <;> ring
    have a := u.slope
    dsimp only [X,Y] at a
    rw [ry_eq0 _ _ _ _ _ nz,sub_zero,ry_eq1 _ _ _ _ _ nn] at a
    exact a
  · have u : Wave O r (rc z z⁻¹ T W L X Y r (x-2) (η*δ z) (η*δ W) M Q G)
        (rc0 z z⁻¹ T W L X Y)
        (rc0 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀))
        (rc1 n n⁻¹ t w l (ax n t w l j₀) (ay n t w l j₀)) := by
      unfold rc rc0 rc1
      convert (((((((((Wave.nat O r 6).neg).mul (hI.pow 2)).mul hM).mul (hr.pow 3)).mul hz).sub ((((Wave.nat O r 3).mul (hI.pow 2)).mul hM).mul (hr.pow 2))).sub (((((Wave.nat O r 24).mul (hI.pow 2)).mul hX).mul (hr.pow 4)).mul (hz.pow 3))).sub (((((Wave.nat O r 12).mul (hI.pow 2)).mul hX).mul (hr.pow 3)).mul (hz.pow 2))) using 1 <;>
        dsimp only [E,M,Q,G,mu,mx,qu,qx,secQ0,secQ1] <;> norm_num <;> ring
    have a := u.slope
    simpa only [rc0,rc1,Nat.cast_zero,sub_zero] using a

  · have a := (hB.sub (tiltB nr d.rr d.rz hP d.hy hX' hY' he)).slope
    dsimp only [X,Y] at a
    rw [oz _ _ _ _ _ nz,sub_zero,ot _ _ _ _ _ _ nn] at a
    exact a
end QSR.Integration.Ord.AxisField.Lower.MixedAK
