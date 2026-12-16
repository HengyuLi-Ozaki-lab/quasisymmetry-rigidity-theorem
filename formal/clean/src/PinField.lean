import PinClosure
import PinIdentityB
import PinIdentityC
import PinIdentityE
import PinIdentityS
import PinIdentityT

/-! The four explicit normalized equations A, B, C, E cannot vanish
together on the positive physical box. No determinant convention or
degree-preservation under specialization is needed. -/
noncomputable section
namespace QSR.PinCert
open Polynomial

def Equations (h x y : ℝ) : Prop :=
  ev h x y a0 = 0 ∧ ev h x y b0 = 0 ∧ ev h x y c0 = 0 ∧ ev h x y e0 = 0

theorem shapes {h x y : ℝ} (lo : 0 < h) (hi : h < 1) (xp : 0 < x)
    (eq : Equations h x y) :
    ev h x y r0 = 0 ∧ ev h x y s0 = 0 ∧ ev h x y t0 = 0 := by
  have rb : ev h x y gB = 128*x^2 := by simp [ev,xe,he,gB]; ring
  have sc : ev h x y gC = 5120*x^3*(h-1)*(h+3*x)^2 := by simp [ev,xe,he,gC]; ring
  have te : ev h x y gE = -512*x^2 := by simp [ev,xe,he,gE]; ring
  have hn : h-1 ≠ 0 := by linarith
  have px : 0 < h + 3*x := by linarith
  exact ⟨checkB.certify h x y eq.1 eq.2.1 (by rw [rb]; positivity),
    checkC.certify h x y eq.1 eq.2.2.1 (by rw [sc]; exact mul_ne_zero (mul_ne_zero (by positivity) hn) (pow_ne_zero _ px.ne')),
    checkE.certify h x y eq.1 eq.2.2.2 (by rw [te]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ xp.ne'))⟩

theorem project_raw {h x y : ℝ}
    (er : ev h x y r0 = 0) (es : ev h x y s0 = 0) (et : ev h x y t0 = 0) :
    aeval h (Pin.integral Pin.rawFirst) = 0 ∧
    aeval h (Pin.integral Pin.rawSecond) = 0 := by
  have ra := checkS.certify h x y er es (by norm_num [gS,ev,xe,he])
  have rb := checkT.certify h x y er et (by norm_num [gT,ev,xe,he])
  have unpack (l : List ℤ) : ev h x y [[l]] = aeval h (Pin.integral l) := by
    rw [ev,ev,xe,xe,mul_zero,mul_zero,add_zero,add_zero,he_aeval]
  rw [unpack] at ra rb
  exact ⟨ra,rb⟩

theorem no_common {h x y : ℝ} (lo : 0 < h) (hi : h < 1) (xp : 0 < x)
    (eq : Equations h x y) : False := by
  obtain ⟨er,es,et⟩ := shapes lo hi xp eq
  obtain ⟨f,g⟩ := project_raw er es et
  exact Pin.no_aspect lo hi f g
end QSR.PinCert

namespace QSR.Integration
open QSR.Target QSR.LocalJet Set

def PinneyScalars : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m →
    let h := 1 - 4*(Pivot.c m)^2/(Pivot.M m)^2
    let x := (Pivot.c m)^2 / Pivot.M m
    ∃ y : ℝ, PinCert.Equations h x y

theorem pinneyProjection_of_scalars (pr : PinneyScalars) : PinneyProjection := by
  intro Ω B p Ψ u ho he hq m r ready sec rows pin
  obtain ⟨y,eq⟩ := pr Ω B p Ψ u ho he hq m r ready sec rows pin
  have box := Pivot.fifth_box ready ho he hq pin.singular
  obtain ⟨er,es,et⟩ := PinCert.shapes box.1 box.2.1 box.2.2.1 eq
  exact PinCert.project_raw er es et

theorem excludePinney_of_scalars (pr : PinneyScalars) : ExcludePinney :=
  excludePinney_of_projection (pinneyProjection_of_scalars pr)

end QSR.Integration
