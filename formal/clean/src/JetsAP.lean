import DefsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK

variable {x z E y Z S T : K} {ξ Zr L₀ J A Y U : ResidueField O}
variable {F : Type} [_root_.Field F]

noncomputable def mxAP (n t w L ξ : F) := (mu n t w L-2*(4*n^2*ξ))/4

noncomputable def uxAP (n t w L ξ : F) :=
  (dm n t w L - ((8*n-16)*mxAP n t w L ξ+2*(2-n)*(4*n^2*ξ)))/4

noncomputable def qxAP (n t X Y : F) :=
  (qu n t - secQ0 n X Y)/4

theorem jets (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0)
    (rz : Reduces O z n)
    (hx : Wave O η x (-2) (-2) A)
    (hy : Wave O η y 0 0 Y)
    (hE : Wave O η E (4*z) (4*n) (4*n^2*ξ))
    (hm : Reduces O (eqM2g x z E (η*δ z)/η) (mu n t w L₀))
    (hq : Reduces O (eqQ2g x z E y (η*δ y)/η) (qu n t))
    (hd : Reduces O (md x z E y (η*δ z) (η*δ (η*δ z))/η) (dm n t w L₀)) :
    Wave O η (η*δ z) (z*(2-z)) (n*(2-n)) (mxAP n t w L₀ ξ) ∧
    Wave O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (uxAP n t w L₀ ξ) ∧
    Wave O η (η*δ y) 0 0 (qxAP n t A Y) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hz := Wave.zero η rz
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have nf : (4 : ResidueField O)≠0 := by norm_num
  have hM : Wave O η (η*δ z) (z*(2-z)) (n*(2-n)) (mxAP n t w L₀ ξ) := by
    refine Wave.make re ne (rz.mul (two.sub rz)) ?_
    unfold mxAP
    convert (hm.add (hx.term.mul hE.slope)).div four nf using 1
    · unfold eqM2g
      ring
    · ring
  refine ⟨hM,?_,?_⟩
  · have wd : Wave O η (md x z E y (η*δ z) 0)
        (-(4*((2-2*z)*(z*(2-z))))) (-(4*((2-2*n)*(n*(2-n)))))
        ((8*n-16)*mxAP n t w L₀ ξ+2*(2-n)*(4*n^2*ξ)) := by
      unfold md
      convert ((((((((Wave.nat O η 4).mul (Wave.nat O η 0)).sub ((((Wave.nat O η 2).sub hz).mul hE).mul hx)).sub (hE.mul hy)).add (((Wave.nat O η 8).mul hz).mul hM)).add (((Wave.nat O η 4).mul hM).mul hx)).add (((Wave.nat O η 4).mul hz).mul hy)).sub ((Wave.nat O η 8).mul hM)) using 1 <;> push_cast <;> ring
    refine Wave.make re ne ((two.sub (two.mul rz)).mul hM.base) ?_
    unfold uxAP
    convert (hd.sub wd.slope).div four nf using 1
    unfold md
    ring
  · have wq : Wave O η (eqQ2g x z E y 0) 0 0 (secQ0 n A Y) := by
      unfold eqQ2g secQ0
      convert (((((((((((((Wave.nat O η 4).mul (Wave.nat O η 0)).sub (hE.mul (hx.pow 2))).sub (hE.mul hy)).add ((Wave.nat O η 4).mul hE)).add (((Wave.nat O η 8).mul hz).mul (hx.pow 2))).add (((Wave.nat O η 8).mul hz).mul hx)).add (((Wave.nat O η 8).mul hz).mul hy)).sub ((Wave.nat O η 16).mul hz)).add ((Wave.nat O η 8).mul (hx.pow 3))).add ((Wave.nat O η 16).mul (hx.pow 2))).add (((Wave.nat O η 16).mul hx).mul hy)).add ((Wave.nat O η 8).mul hy)) using 1 <;> push_cast <;> ring
    refine Wave.make re ne (Reduces.zero O) ?_
    unfold qxAP
    convert (hq.sub wq.slope).div four nf using 1
    unfold eqQ2g
    ring

theorem z_wave (co : ConstantsIn O) (ne : η≠0) (re : Reduces O η 0)
    (hz : Reduces O z n) (nn : n≠0) (rz : Reduces O Z Zr)
    (d : Reduces O ((E-4*z)/η) (4*n^2*ξ))
    (eq : S*T=Z*E) :
    Wave O η Z (S*T/(4*z)) Zr (-n*ξ*Zr) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nz := hz.nonzero nn
  have four : Reduces O 4 4 := by simpa using num O 4
  have ns : 4*n≠0 := mul_ne_zero (by norm_num) nn
  have sc := ((rz.neg.mul d).div (four.mul hz) ns)
  have diff : Reduces O ((Z-S*T/(4*z))/η) (-n*ξ*Zr) := by
    convert sc using 1
    · rw [eq]
      field_simp
      ring
    · rw [eq_div_iff ns]
      ring
  have u := rz.sub (diff.mul re)
  rw [div_mul_cancel₀ _ ne,sub_sub_cancel,mul_zero,sub_zero] at u
  exact ⟨u,rz,diff⟩

end QSR.Integration.Ord.AxisField.Lower.RawAP
