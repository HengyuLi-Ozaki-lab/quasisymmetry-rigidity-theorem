import XY41

/-! Correct the differentiated quadratic curl contraction for the
derivatives of its coefficients. All slots occur linearly. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LRate
open QSR.Target QSR.LocalJet
open private first_contraction from Rates37
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3400000

noncomputable def correction (c : DataG) (p : Slots) : K :=
  c.e0 p + 2*c.d*p.h + c.d/c.k^2*p.w - (c.d*c.j+c.k*c.e)*p.v

theorem algebra (k j a b d e t X Z s : K) (hk : k ≠ 0) (ha : a ≠ 0) :
    let x := (4*k/a)*d + (-4*k^2*j)
    let y := (2*k^4/a)*e + (2*k^4*(b/a+j^2)-2)
    correction (frameG k j a b d e t) (slotsG k j a X Z s) =
      a^2/(4*k^6)*(y*X-x*Z-j*k^2*(x*X+y*Z)+x*s/2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  dsimp only [correction,DataG.e0,frameG,slotsG]
  field_simp (config := { maxDischargeDepth := 80 }) [hk,ha]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem actual (rows : FieldRows h r) :
    let w := q h r
    δ (2*k h*w.h () - w.u 1 ()/k h - k h*j h*w.v 0 ()) -
      correction (coefficientsG h r) (realQ h r) ∈ L h 1 := by
  intro w
  have two : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have hk := (coeff h r).hk
  let E := (coefficientsG h r).e0 (realQ h r)
  have eq : δ (2*k h*w.h () - w.u 1 ()/k h - k h*j h*w.v 0 ()) -
      correction (coefficientsG h r) (realQ h r) =
      2*k h*δ (w.h ()) - δ (w.u 1 ())/k h - k h*j h*δ (w.v 0 ()) - E := by
    change _ - (E + 2*δ (k h)*w.h () + δ (k h)/(k h)^2*w.u 1 () -
      (δ (k h)*j h+k h*δ (j h))*w.v 0 ()) = _
    simp only [map_sub,Derivation.leibniz,smul_eq_mul,two,deriv_div δ _ (k h) hk]
    field_simp [hk]
    ring
  rw [eq]
  exact first_contraction h r rows

theorem replace (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let c := coefficientsG h r
    let p := realQ h r
    let z := leadingQ h r f
    TraceDiff.Gap (L h 1) (correction c p) (correction c z) := by
  intro c p z
  have cf := coeff h r
  have a := quad_seq h r f rows mf
  have hu : TraceDiff.Gap (L h 1) p.u z.u := (a.u0 0).error.base_mem
  have hw : TraceDiff.Gap (L h 1) p.w z.w := (a.u1 0).error.base_mem
  have hr : TraceDiff.Gap (L h 1) p.r z.r := (a.u2 0).error.base_mem
  have hh : TraceDiff.Gap (L h 1) p.h z.h := (a.pure 0).error.base_mem
  have hv : TraceDiff.Gap (L h 1) p.v z.v := (a.v0 0).error.base_mem
  have hl : TraceDiff.Gap (L h 1) p.l z.l := (a.v1 0).error.base_mem
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have uv := (hu.left cf.tau).add (hv.left cf.b)
  have wr := (((hv.left (neg_mem cf.tau)).add (hr.left (mul_mem two cf.b))).sub
    (hu.left (mul_mem two cf.a))).div cf.km
  have wl := ((hw.left cf.tau).add (hl.left (mul_mem two cf.b))).sub (hh.left (mul_mem two cf.a))
  have uv0 := (hu.left cf.bym.2.1).add (hh.left cf.bym.2.2)
  have wv0 := (hw.left cf.bx.2.1).add (hv.left cf.bx.2.2)
  have e0 : TraceDiff.Gap (L h 1) (c.e0 p) (c.e0 z) :=
    ((((((uv.left cf.km).sub uv0).left two).add wv0).sub wr).sub (wl.left (mul_mem cf.km cf.jm))).neg
  exact ((e0.add (hh.left (mul_mem two cf.dk))).add
    (hw.left (div_mem cf.dk (pow_mem cf.km 2)))).sub
      (hv.left (add_mem (mul_mem cf.dk cf.jm) (mul_mem cf.km cf.dj)))

end QSR.Integration.Ord.AxisField.Third.LRate
