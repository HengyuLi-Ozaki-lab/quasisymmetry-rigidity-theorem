import ExactAZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ThirdAZ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {P y z E Q₀ M₀ U₀ T W L J x y₀ m f g q₀ r : K}
  {a2 b2 X Y m₁ f₁ d₃ h₃ g₃ u q₃ l : ResidueField O}

theorem leading (ne : η≠0) (re : Reduces O η 0)
    (rx : Reduces O ((P-y)/η) m₁)
    (r2 : Reduces O ((P-y-η*m)/η^2) u) :
    Reduces O m m₁ := by
  rw [quotient ne] at r2
  have h := r2.mul re
  rw [div_mul_cancel₀ _ ne,mul_zero] at h
  have m' := rx.sub h
  rwa [sub_sub_cancel,sub_zero] at m'

theorem exactQ (ne : η≠0) (a d v : K) :
    (eqQ2g P z E y Q₀/η-qu z T-η*corrQ z T W L x a d m v f)/η^2 =
      q3 ((rawH P z E y Q₀ M₀ U₀/η-MixedAK.h0 z T W L-η*f)/η^2)
         ((md P z E y M₀ U₀/η-dm z T W L-η*flowM z T W L x a d m v)/η^2)
         z ((eqM2g P z E M₀/η-mu z T W L-η*m)/η^2) := by
  apply nextQ ne (u:=eqQ2g P z E y Q₀) (v:=md P z E y M₀ U₀) (w:=eqM2g P z E M₀)
    (μ:=mu z T W L) (μ₁:=dm z T W L) (m₂:=m) (r:=f) (d:=flowM z T W L x a d m v)
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ ne)]
    rfl
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ ne)]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ ne)]
  · unfold corrQ flowM
    ring

theorem readQ (co : ConstantsIn O) (ne : η≠0) (rz : Reduces O z n)
    (a d v : K)
    (rm : Reduces O ((eqM2g P z E M₀/η-mu z T W L-η*m)/η^2) u)
    (rh : Reduces O ((rawH P z E y Q₀ M₀ U₀/η-MixedAK.h0 z T W L-η*f)/η^2) h₃)
    (rd : Reduces O ((md P z E y M₀ U₀/η-dm z T W L-η*flowM z T W L x a d m v)/η^2) d₃) :
    Reduces O ((eqQ2g P z E y Q₀/η-qu z T-η*corrQ z T W L x a d m v f)/η^2) (q3 h₃ d₃ n u) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa using num O 4
  have two : Reduces O 2 2 := by simpa using num O 2
  rw [exactQ ne]
  exact ((rh.add rd).add ((rz.add four).mul rm)).div two (by norm_num)

theorem valueB {m3 h3 g3 q3 x₁ y₁ α β μ h0 : K} {μ₀ h : ResidueField O}
    (co : ConstantsIn O) (re : Reduces O η 0) (rz : Reduces O z n)
    (rx : Reduces O x₁ X) (ry : Reduces O y₁ Y) (ra : Reduces O α a2) (rb : Reduces O β b2)
    (rμ : Reduces O μ μ₀) (rm : Reduces O m m₁) (ru : Reduces O m3 u)
    (rh : Reduces O h0 h) (rf : Reduces O f f₁) (rv : Reduces O h3 h₃)
    (rg : Reduces O g3 g₃) (rq : Reduces O q3 q₃) :
    Reduces O (movedB z η x₁ y₁ α β μ m m3 h0 f h3 g3 q3)
      (b3 g₃ b2 a2 X μ₀ Y m₁ u h f₁ h₃ n q₃) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c := num O
  have a := ((c 12).mul rb).sub ((c 58).mul ra)
  have d := (((c 12).mul ry).sub ((c 58).mul rx)).add (((c 18).mul re).mul (rx.pow 2))
  have t := ((c 182).neg.add (re.mul d)).mul ru
  have y := ((rg.neg.add ((a.add ((c 18).mul (rx.pow 2))).mul rμ)).add (d.mul rm)).add t
  have u := ((y.sub (((c 6).mul ra).mul rh)).sub (((c 6).mul rx).mul rf)).sub
    (((c 40).add (((c 6).mul re).mul rx)).mul rv)
  unfold movedB b3
  convert (u.add ((((c 6).mul rz).add (c 56)).mul rq)).div (c 6) (by norm_num) using 1 <;>
    push_cast <;> ring

theorem readB (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0) (rz : Reduces O z n)
    (rx : Reduces O ((P+2)/η) X) (ry : Reduces O (y/η) Y)
    (ra : Reduces O ((P+2-η*x)/η^2) a2) (rb : Reduces O ((y-η*y₀)/η^2) b2)
    (rμ : Reduces O (mu z T W L) (mu n t w l)) (rm : Reduces O m m₁)
    (rh : Reduces O (MixedAK.h0 z T W L) (MixedAK.h0 n t w l)) (rf : Reduces O f f₁)
    (ru : Reduces O ((eqM2g P z E M₀/η-mu z T W L-η*m)/η^2) u)
    (rv : Reduces O ((rawH P z E y Q₀ M₀ U₀/η-MixedAK.h0 z T W L-η*f)/η^2) h₃)
    (rg : Reduces O ((rawG P z E y Q₀ M₀ U₀/η-MixedAK.b0 z T W L J-η*g)/η^2) g₃)
    (rq : Reduces O ((eqQ2g P z E y Q₀/η-qu z T-η*q₀)/η^2) q₃) :
    Reduces O ((eqB2g P z E y/η-bu z T W L J-η*corrB z T W L x y₀ m f g q₀)/η^2)
      (b3 g₃ b2 a2 X (mu n t w l) Y m₁ u (MixedAK.h0 n t w l) f₁ h₃ n q₃) := by
  have px : P= -2+η*((P+2)/η) := by rw [mul_div_cancel₀ _ ne];ring
  have py : y=η*(y/η) := by rw [mul_div_cancel₀ _ ne]
  have ex : (P+2)/η=x+η*((P+2-η*x)/η^2) := by
    rw [sq,←div_div,mul_div_cancel₀ _ ne,sub_div,mul_div_cancel_left₀ _ ne];ring
  have ey : y/η=y₀+η*((y-η*y₀)/η^2) := by
    rw [sq,←div_div,mul_div_cancel₀ _ ne,sub_div,mul_div_cancel_left₀ _ ne];ring
  rw [nextB ne px py ex ey rfl rfl rfl rfl]
  exact valueB co re rz rx ry ra rb rμ rm ru rh rf rv rg rq

end QSR.Integration.Ord.AxisField.Lower.ThirdAZ
