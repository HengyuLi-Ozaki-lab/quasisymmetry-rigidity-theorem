import WaveAU
import JetsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {F : Type} [_root_.Field F]
noncomputable def secondM (n ξ X rp : F) :=
  (rp+4*n^2*ξ*X)/4
noncomputable def secondQ (n ξ X Y α β rq : F) :=
  (rq-(-8*α*n+32*α+4*β*n-24*β+16*n^2*ξ*X-4*n^2*ξ*Y+4*n*X^2-32*X^2+16*X*Y))/4
noncomputable def secondU (n ξ X Y M m₂ rd : F) :=
  (rd-((8*n-16)*m₂-4*n^2*ξ*((2-n)*X+Y)+4*M*X))/4

variable {x y z x₀ x₁ y₀ y₁ E ρ T W L Z S : K}
    {u₀ u₁ v₀ v₁ v₂ ξ A Y l α β rp rq rd Zr : ResidueField O}

theorem lift (ne : η≠0) (re : Reduces O η 0) (a : Wave O η x x₀ u₀ u₁)
    (b : Reduces O ((x-x₀-η*x₁)/η^2) v₂) : Wave2 O η x x₀ x₁ u₀ u₁ v₂ := by
  refine ⟨a,?_,b⟩
  have u := b.mul re
  rw [mul_zero,sq,←div_div,div_mul_cancel₀ _ ne,sub_div,mul_div_cancel_left₀ _ ne] at u
  have d := a.slope.sub u
  rw [sub_sub_cancel,sub_zero] at d
  exact d

theorem solve (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0) (a : Wave O η x x₀ u₀ u₁)
    (b : Wave2 O η y (-(4*x₀)) y₁ v₀ v₁ v₂)
    (r : Reduces O (((4*x+y)/η-E)/η) rp) :
    Wave2 O η x x₀ ((E-y₁)/4) u₀ u₁ ((rp-v₂)/4) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa using num O 4
  apply lift ne re a
  convert (r.sub b.sec).div four (by norm_num) using 1
  field_simp
  ring

theorem derive (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0)
    (rz : Reduces O z n) (rρ : Reduces O ρ ξ) (e : E=4*z+η*(4*z^2*ρ))
    (hx : Wave2 O η x (-2) x₁ (-2) A α)
    (hy : Wave2 O η y 0 y₁ 0 Y β)
    (mz : Wave O η (η*δ z) (z*(2-z)) (n*(2-n)) (mxAP n t w l ξ))
    (uz : Wave O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (uxAP n t w l ξ))
    (qz : Wave O η (η*δ y) 0 0 (qxAP n t A Y))
    (rm : Reduces O ((eqM2g x z E (η*δ z)/η-mu z T W L)/η) rp)
    (rq₁ : Reduces O ((eqQ2g x z E y (η*δ y)/η-qu z T)/η) rq)
    (rd₁ : Reduces O ((md x z E y (η*δ z) (η*δ (η*δ z))/η-dm z T W L)/η) rd) :
    Wave2 O η (η*δ z) (z*(2-z)) (mxAP z T W L ρ)
      (n*(2-n)) (mxAP n t w l ξ) (secondM n ξ A rp) ∧
    Wave2 O η (η*δ y) 0 (qxAP z T x₁ y₁)
      0 (qxAP n t A Y) (secondQ n ξ A Y α β rq) ∧
    Wave2 O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) (uxAP z T W L ρ)
      ((2-2*n)*(n*(2-n))) (uxAP n t w l ξ) (secondU n ξ A Y (mxAP n t w l ξ) (secondM n ξ A rp) rd) := by
  have hz := Wave2.zero η rz
  have hE : Wave2 O η E (4*z) (4*z^2*ρ) (4*n) (4*n^2*ξ) 0 := by
    have four : Reduces O 4 4 := by simpa using num O 4
    refine Wave2.make ne re (four.mul rz) ((four.mul (rz.pow 2)).mul rρ) ?_
    rw [e,add_sub_cancel_left,sub_self,zero_div]
    exact Reduces.zero O
  have hM : Wave2 O η (η*δ z) (z*(2-z)) (mxAP z T W L ρ)
      (n*(2-n)) (mxAP n t w l ξ) (secondM n ξ A rp) := by
    have g : Wave2 O η (eqM2g x z E 0) (-(4*(z*(2-z)))) (2*(4*z^2*ρ))
        (-(4*(n*(2-n)))) (2*(4*n^2*ξ)) (-(4*n^2*ξ*A)) := by
      unfold eqM2g
      convert ((((((Wave2.nat O η 4).mul (Wave2.nat O η 0)).sub (hE.mul hx)).add ((Wave2.nat O η 4).mul (hz.pow2))).add (((Wave2.nat O η 4).mul hz).mul hx)).sub ((Wave2.nat O η 8).mul hz)) using 1 <;> push_cast <;> ring
    have ee : eqM2g x z E (η*δ z)=4*(η*δ z)+eqM2g x z E 0 := by unfold eqM2g;ring
    rw [ee] at rm
    convert solve co ne re mz g rm using 1
    unfold secondM
    ring
  refine ⟨hM,?_,?_⟩
  · have g : Wave2 O η (eqQ2g x z E y 0) (-(4*0)) (secQ0 z x₁ y₁)
        0 (secQ0 n A Y)
        (-8*α*n+32*α+4*β*n-24*β+16*n^2*ξ*A-4*n^2*ξ*Y+4*n*A^2-32*A^2+16*A*Y) := by
      unfold eqQ2g secQ0
      convert (((((((((((((Wave2.nat O η 4).mul (Wave2.nat O η 0)).sub (hE.mul (hx.pow2))).sub (hE.mul hy)).add ((Wave2.nat O η 4).mul hE)).add (((Wave2.nat O η 8).mul hz).mul (hx.pow2))).add (((Wave2.nat O η 8).mul hz).mul hx)).add (((Wave2.nat O η 8).mul hz).mul hy)).sub ((Wave2.nat O η 16).mul hz)).add ((Wave2.nat O η 8).mul (hx.pow3))).add ((Wave2.nat O η 16).mul (hx.pow2))).add (((Wave2.nat O η 16).mul hx).mul hy)).add ((Wave2.nat O η 8).mul hy)) using 1 <;> push_cast <;> ring
    have ee : eqQ2g x z E y (η*δ y)=4*(η*δ y)+eqQ2g x z E y 0 := by unfold eqQ2g;ring
    rw [ee] at rq₁
    exact solve co ne re qz g rq₁
  · have g : Wave2 O η (md x z E y (η*δ z) 0) (-(4*((2-2*z)*(z*(2-z)))))
        ((8*z-16)*mxAP z T W L ρ+2*(2-z)*(4*z^2*ρ))
        (-(4*((2-2*n)*(n*(2-n))))) ((8*n-16)*mxAP n t w l ξ+2*(2-n)*(4*n^2*ξ))
        ((8*n-16)*secondM n ξ A rp-4*n^2*ξ*((2-n)*A+Y)+4*mxAP n t w l ξ*A) := by
      unfold md
      convert ((((((((Wave2.nat O η 4).mul (Wave2.nat O η 0)).sub ((((Wave2.nat O η 2).sub hz).mul hE).mul hx)).sub (hE.mul hy)).add (((Wave2.nat O η 8).mul hz).mul hM)).add (((Wave2.nat O η 4).mul hM).mul hx)).add (((Wave2.nat O η 4).mul hz).mul hy)).sub ((Wave2.nat O η 8).mul hM)) using 1 <;> push_cast <;> ring
    have ee : md x z E y (η*δ z) (η*δ (η*δ z))=4*(η*δ (η*δ z))+md x z E y (η*δ z) 0 := by
      unfold md
      ring
    rw [ee] at rd₁
    exact solve co ne re uz g rd₁

end QSR.Integration.Ord.AxisField.Lower.RawAU
