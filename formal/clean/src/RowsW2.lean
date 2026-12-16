import CheckHW2
import CheckGW2
import CarryHW2
import CarryGW2
import JetsW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable (r : Remaining)

private theorem lowW2 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (ht : η*(k h)^2 ∈ O) (n d : ℕ) (rem : Term55)
    (cert : check70 (2*d) n d (Pack.runCode rem) = true) :
    Reduces O (η^n * read55 h r rem) 0 := by
  have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have lt : (k h)⁻¹^2/(k h)⁻¹^2 ∈ O := by rw [div_self ne];exact O.one_mem
  have le : η/(k h)⁻¹^2 ∈ O := by rw [inv_pow,div_inv_eq_mul];exact ht
  have val := low70 h r co st g.tiny ne lt le (slots70 h r co st g hw hu) _ n d rem cert
  rwa [pow_mul,mul_div_cancel_left₀ _ (pow_ne_zero d ne)] at val

theorem zeroW2 (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*(k h)^2 ∈ O) :
    Reduces O (η^5*read55 h r faceHW2) 0 ∧ Reduces O (η^6*read55 h r faceGW2) 0 := by
  have hh := lowW2 h r co st g hw hu ht 5 3 remHW2 checkHW2
  have gg := lowW2 h r co st g hw hu ht 6 4 remGW2 checkGW2
  have q : read55 h r originalH59 = 0 := hstar_read h r rows
  have s : read55 h r combo72 = 0 := vanish72 h r rows
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  simp only [remHW2,remGW2,H81,G81,sub,mul,q,s,mul_zero,zero_sub,mul_neg] at hh gg
  exact ⟨by simpa only [neg_neg,neg_zero] using hh.neg,by simpa only [neg_neg,neg_zero] using gg.neg⟩

noncomputable def statHW2 {F : Type} [Field F] (t a b w v p c : F) :=
  polyHW2 t a b w (-2*v) 1 (1+p) ((1+p)*(1+2*p)) ((1+p)*(1+2*p)*(1+3*p))
    (-2*v*(c-2)) (-2*v*(c-2)*(c-2+p)) (-2*v*(c-2)*(c-2+p)*(c-2+2*p))

noncomputable def statGW2 {F : Type} [Field F] (t a b w l j7 j8 v p c : F) :=
  polyGW2 t a b w l j7 j8 (-2*v) 1 (1+p) ((1+p)*(1+2*p)) ((1+p)*(1+2*p)*(1+3*p))
    (-2*v*(c-2)) (-2*v*(c-2)*(c-2+p)) (-2*v*(c-2)*(c-2+p)*(c-2+2*p))

theorem rowsW2 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    {w v t p c : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c 0 0) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    let j7 := putConstant co (r.p₂ 1:ℂ)
    let j8 := putConstant co (r.p₂ 2:ℂ)
    statHW2 t a b w v p c=0 ∧ statGW2 t a b w l j7 j8 v p c=0 := by
  intro a b l j7 j8
  obtain ⟨hs,x1,x2,x3,x4,y1,y2,y3⟩ := jetsW2 h r st g hw hu f
  obtain ⟨hh,gg⟩ := zeroW2 h r rows co st g (as_member hw) (as_member hu) (as_member f.speed)
  have const (a : ℝ) : Reduces O (realInclusion a) (putConstant co (a:ℂ)) := co.specialize _
  have w₀ : Reduces O (read55 h r W74) w := by rw [(readS74 h r).2.2.1]; exact hw
  have ehr := moveHW2 f.speed (const m.a) (const m.b) w₀ hs x1 x2 x3 x4 y1 y2 y3
  have egr := moveGW2 f.speed (const m.a) (const m.b) w₀ (const m.lam)
    (const (r.p₂ 1)) (const (r.p₂ 2)) hs x1 x2 x3 x4 y1 y2 y3
  exact ⟨ehr.unique hh,egr.unique gg⟩

end QSR.Integration.Ord.AxisField.Lower

