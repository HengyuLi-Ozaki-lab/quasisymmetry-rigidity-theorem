import RowsW2
import AllJetsW2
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

theorem pairNextW2 {x y : ResidueField O} (g : Tangent69 h O η)
    (a : Pair74 h O η 1 x y) : ∃ z, Pair74 h O η 1 y z := by
  obtain ⟨w,mw,_,v⟩ := a
  rw [one_mul] at v
  have mt := mul_mem g.inside (intrinsic_stable h _ mw)
  have z := Reduces.self (⟨_,g.regular _ mt (as_member v)⟩:O)
  exact ⟨_,_,mt,by rw [one_mul];exact v,by rw [one_mul];exact z⟩

noncomputable def motionHW2 {F : Type} [Field F] (t a b w v p c q e Q E : F) :=
  polyHW2 t a b w (-2*v) 1 (1+p) (q+(1+p)*(1+2*p)) (Q+(3+4*p)*q+(1+3*p)*(q+(1+p)*(1+2*p)))
    (-2*v*(c-2)) (-2*v*(e+(c-2)*(c-2+p)))
    (-2*v*(E+e*(c-2+p)+(c-2)*(e+q)+(c-2+2*p)*(e+(c-2)*(c-2+p))))

noncomputable def motionGW2 {F : Type} [Field F] (t a b w l j7 j8 v p c q e Q E : F) :=
  polyGW2 t a b w l j7 j8 (-2*v) 1 (1+p) (q+(1+p)*(1+2*p)) (Q+(3+4*p)*q+(1+3*p)*(q+(1+p)*(1+2*p)))
    (-2*v*(c-2)) (-2*v*(e+(c-2)*(c-2+p)))
    (-2*v*(E+e*(c-2+p)+(c-2)*(e+q)+(c-2+2*p)*(e+(c-2)*(c-2+p))))

theorem projectedW2 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    {w v t p c q e Q E : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e)
    (dq : Pair74 h O (X h)⁻¹ 1 q Q) (de : Pair74 h O (X h)⁻¹ 1 e E) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    let l := putConstant co (m.lam:ℂ)
    let j7 := putConstant co (r.p₂ 1:ℂ)
    let j8 := putConstant co (r.p₂ 2:ℂ)
    motionHW2 t a b w v p c q e Q E=0 ∧ motionGW2 t a b w l j7 j8 v p c q e Q E=0 := by
  intro a b l j7 j8
  obtain ⟨hs,x1,x2,x3,x4,y1,y2,y3⟩ := allJetsW2 h r st g hw hu f dq de
  obtain ⟨hh,gg⟩ := zeroW2 h r rows co st g (as_member hw) (as_member hu) (as_member f.speed)
  have const (a : ℝ) : Reduces O (realInclusion a) (putConstant co (a:ℂ)) := co.specialize _
  have w₀ : Reduces O (read55 h r W74) w := by rw [(readS74 h r).2.2.1]; exact hw
  have ehr := moveHW2 f.speed (const m.a) (const m.b) w₀ hs x1 x2 x3 x4 y1 y2 y3
  have egr := moveGW2 f.speed (const m.a) (const m.b) w₀ (const m.lam)
    (const (r.p₂ 1)) (const (r.p₂ 2)) hs x1 x2 x3 x4 y1 y2 y3
  exact ⟨ehr.unique hh,egr.unique gg⟩

end QSR.Integration.Ord.AxisField.Lower

