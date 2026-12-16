import DataAK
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

noncomputable def secQ (z r p y X Y e : F) :=
  8*X^3*e^2 - 24*X^2*e*p + 4*X^2*e*r*z^2 - 4*X^2*e*z - 16*X^2*e - 16*X*Y*e + 24*X*p^2 - 8*X*p*r*z^2 + 8*X*p*z + 32*X*p + 16*X*y + 8*X*z + 16*Y*p - 4*Y*r*z^2 + 4*Y*z + 8*Y
noncomputable def secQ0 (z X Y : F) := -8*X*z + 32*X + 4*Y*z - 24*Y
noncomputable def secQ1 (z X Y : F) := -32*X*z^2 + 192*X*z - 4*Y*z^2 - 96*Y*z
theorem diffQ (z r p y X Y e : F) :
    rowQ z (p+2) y (4*z^2*r) - rowQ z (p-e*X+2) (y-e*Y) (4*z^2*r) =
      e*secQ z r p y X Y e := by
  unfold rowQ eqQ2g secQ
  ring

theorem tiltQ {X Y : K} (nr : r≠0) (rr : Reduces O r 0)
    (hz : Reduces O z n)
    (hp : Wave O r x (-2) (-2) (-6*n)) (hy : Wave O r y 0 0 (-12*n))
    (hX : Reduces O X A) (hY : Reduces O Y U)
    (he : Wave O r η 0 0 0) :
    Wave O r (secQ z r x y X Y η) (secQ0 z X Y) (secQ0 n A U) (secQ1 n A U) := by
  have hz := Wave.zero r hz
  have hX := Wave.zero r hX
  have hY := Wave.zero r hY
  have hr : Wave O r r 0 0 1 := ⟨Reduces.zero O,rr,by rw [sub_zero,div_self nr];exact Reduces.one O⟩
  unfold secQ secQ0 secQ1
  convert ((((((((((((((((((Wave.nat O r 8).mul (hX.pow 3)).mul (he.pow 2)).sub ((((Wave.nat O r 24).mul (hX.pow 2)).mul he).mul hp)).add (((((Wave.nat O r 4).mul (hX.pow 2)).mul he).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 4).mul (hX.pow 2)).mul he).mul hz)).sub (((Wave.nat O r 16).mul (hX.pow 2)).mul he)).sub ((((Wave.nat O r 16).mul hX).mul hY).mul he)).add (((Wave.nat O r 24).mul hX).mul (hp.pow 2))).sub (((((Wave.nat O r 8).mul hX).mul hp).mul hr).mul (hz.pow 2))).add ((((Wave.nat O r 8).mul hX).mul hp).mul hz)).add (((Wave.nat O r 32).mul hX).mul hp)).add (((Wave.nat O r 16).mul hX).mul hy)).add (((Wave.nat O r 8).mul hX).mul hz)).add (((Wave.nat O r 16).mul hY).mul hp)).sub ((((Wave.nat O r 4).mul hY).mul hr).mul (hz.pow 2))).add (((Wave.nat O r 4).mul hY).mul hz)).add ((Wave.nat O r 8).mul hY)) using 1 <;> norm_num <;> ring

noncomputable def secB (z r p y X Y e : F) :=
  -8*X^4*e^3 + 32*X^3*e^2*p - 4*X^3*e^2*r*z^2 - 4*X^3*e^2*z - 16*X^3*e^2 + 16*X^2*Y*e^2 - 48*X^2*e*p^2 + 12*X^2*e*p*r*z^2 + 12*X^2*e*p*z + 48*X^2*e*p + 4*X^2*e*r*z^3 + 16*X^2*e*r*z^2 - 16*X^2*e*y - 4*X^2*e*z^2 - 16*X^2*e*z + 176*X^2*e - 32*X*Y*e*p + 4*X*Y*e*r*z^2 + 4*X*Y*e*z + 8*X*Y*e + 32*X*p^3 - 12*X*p^2*r*z^2 - 12*X*p^2*z - 48*X*p^2 - 8*X*p*r*z^3 - 32*X*p*r*z^2 + 32*X*p*y + 8*X*p*z^2 + 32*X*p*z - 352*X*p - 4*X*r*y*z^2 + 64*X*r*z^2 - 4*X*y*z - 8*X*y + 8*X*z^2 + 16*X*z - 160*X - 8*Y^2*e + 16*Y*p^2 - 4*Y*p*r*z^2 - 4*Y*p*z - 8*Y*p - 4*Y*r*z^3 + 16*Y*y + 4*Y*z^2 + 16*Y*z - 128*Y
noncomputable def secB0 (z X Y : F) := -8*X*z^2 - 96*X*z + 96*X + 4*Y*z^2 + 24*Y*z - 48*Y
noncomputable def secB1 (z X Y : F) := -32*X*z^3 - 352*X*z^2 - 480*X*z - 4*Y*z^3 + 32*Y*z^2 + 240*Y*z
theorem diffB (z r p y X Y e : F) :
    rowL z (p+2) y (4*z^2*r) - rowL z (p-e*X+2) (y-e*Y) (4*z^2*r) =
      e*secB z r p y X Y e := by
  unfold rowL eqB2g secB
  ring

theorem tiltB {X Y : K} (nr : r≠0) (rr : Reduces O r 0)
    (hz : Reduces O z n)
    (hp : Wave O r x (-2) (-2) (-6*n)) (hy : Wave O r y 0 0 (-12*n))
    (hX : Reduces O X A) (hY : Reduces O Y U)
    (he : Wave O r η 0 0 0) :
    Wave O r (secB z r x y X Y η) (secB0 z X Y) (secB0 n A U) (secB1 n A U) := by
  have hz := Wave.zero r hz
  have hX := Wave.zero r hX
  have hY := Wave.zero r hY
  have hr : Wave O r r 0 0 1 := ⟨Reduces.zero O,rr,by rw [sub_zero,div_self nr];exact Reduces.one O⟩
  unfold secB secB0 secB1
  convert ((((((((((((((((((((((((((((((((((((((((((((((((((Wave.nat O r 8).neg).mul (hX.pow 4)).mul (he.pow 3)).add ((((Wave.nat O r 32).mul (hX.pow 3)).mul (he.pow 2)).mul hp)).sub (((((Wave.nat O r 4).mul (hX.pow 3)).mul (he.pow 2)).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 4).mul (hX.pow 3)).mul (he.pow 2)).mul hz)).sub (((Wave.nat O r 16).mul (hX.pow 3)).mul (he.pow 2))).add ((((Wave.nat O r 16).mul (hX.pow 2)).mul hY).mul (he.pow 2))).sub ((((Wave.nat O r 48).mul (hX.pow 2)).mul he).mul (hp.pow 2))).add ((((((Wave.nat O r 12).mul (hX.pow 2)).mul he).mul hp).mul hr).mul (hz.pow 2))).add (((((Wave.nat O r 12).mul (hX.pow 2)).mul he).mul hp).mul hz)).add ((((Wave.nat O r 48).mul (hX.pow 2)).mul he).mul hp)).add (((((Wave.nat O r 4).mul (hX.pow 2)).mul he).mul hr).mul (hz.pow 3))).add (((((Wave.nat O r 16).mul (hX.pow 2)).mul he).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 16).mul (hX.pow 2)).mul he).mul hy)).sub ((((Wave.nat O r 4).mul (hX.pow 2)).mul he).mul (hz.pow 2))).sub ((((Wave.nat O r 16).mul (hX.pow 2)).mul he).mul hz)).add (((Wave.nat O r 176).mul (hX.pow 2)).mul he)).sub (((((Wave.nat O r 32).mul hX).mul hY).mul he).mul hp)).add ((((((Wave.nat O r 4).mul hX).mul hY).mul he).mul hr).mul (hz.pow 2))).add (((((Wave.nat O r 4).mul hX).mul hY).mul he).mul hz)).add ((((Wave.nat O r 8).mul hX).mul hY).mul he)).add (((Wave.nat O r 32).mul hX).mul (hp.pow 3))).sub (((((Wave.nat O r 12).mul hX).mul (hp.pow 2)).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 12).mul hX).mul (hp.pow 2)).mul hz)).sub (((Wave.nat O r 48).mul hX).mul (hp.pow 2))).sub (((((Wave.nat O r 8).mul hX).mul hp).mul hr).mul (hz.pow 3))).sub (((((Wave.nat O r 32).mul hX).mul hp).mul hr).mul (hz.pow 2))).add ((((Wave.nat O r 32).mul hX).mul hp).mul hy)).add ((((Wave.nat O r 8).mul hX).mul hp).mul (hz.pow 2))).add ((((Wave.nat O r 32).mul hX).mul hp).mul hz)).sub (((Wave.nat O r 352).mul hX).mul hp)).sub (((((Wave.nat O r 4).mul hX).mul hr).mul hy).mul (hz.pow 2))).add ((((Wave.nat O r 64).mul hX).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 4).mul hX).mul hy).mul hz)).sub (((Wave.nat O r 8).mul hX).mul hy)).add (((Wave.nat O r 8).mul hX).mul (hz.pow 2))).add (((Wave.nat O r 16).mul hX).mul hz)).sub ((Wave.nat O r 160).mul hX)).sub (((Wave.nat O r 8).mul (hY.pow 2)).mul he)).add (((Wave.nat O r 16).mul hY).mul (hp.pow 2))).sub (((((Wave.nat O r 4).mul hY).mul hp).mul hr).mul (hz.pow 2))).sub ((((Wave.nat O r 4).mul hY).mul hp).mul hz)).sub (((Wave.nat O r 8).mul hY).mul hp)).sub ((((Wave.nat O r 4).mul hY).mul hr).mul (hz.pow 3))).add (((Wave.nat O r 16).mul hY).mul hy)).add (((Wave.nat O r 4).mul hY).mul (hz.pow 2))).add (((Wave.nat O r 16).mul hY).mul hz)).sub ((Wave.nat O r 128).mul hY)) using 1 <;> norm_num <;> ring
end QSR.Integration.Ord.AxisField.Lower.MixedAK
