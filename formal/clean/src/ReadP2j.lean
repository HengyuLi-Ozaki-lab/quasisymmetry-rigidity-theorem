import FormsP2j
import CheckP2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem readP2j (r : Remaining) :
    read55 h r rawP2j = unscaledP2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h)))) := by
  obtain ⟨cx,cy⟩ := read2g h r
  obtain ⟨_,_,ww,_⟩ := readS74 h r
  rw [← cx,← cy,← ww]
  have lm (i : ℕ) : read55 h r (.lit i)=(i:K) := rfl
  have ad (p q : Term55) : read55 h r (.add p q)=read55 h r p+read55 h r q := rfl
  have ml (p q : Term55) : read55 h r (.mul p q)=read55 h r p*read55 h r q := rfl
  have ne (p : Term55) : read55 h r (.neg p)= -read55 h r p := rfl
  have pw (p : Term55) (i : ℕ) : read55 h r (.pow p i)=read55 h r p^i := rfl
  simp only [rawP2j,unscaledP2j,lm,ad,ml,ne,pw,Nat.cast_one,Nat.cast_ofNat]
  <;> rfl

theorem tinyP2j (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) :
    Tiny134 O (η^2) (η^5*unscaledP2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) ((x2g h)) (δ (x2g h)) (δ (δ (x2g h))) (δ (δ (δ (x2g h)))) ((y2g h)) (δ (y2g h)) (δ (δ (y2g h))) (δ (δ (δ (y2g h))))) := by
  have pp := small2g h r co st g hw hu ht 3 2 remP2j checkP2j
  change Reduces O (η^3*(2*k h^2 * read55 h r P81 - read55 h r rawP2j)) 0 at pp
  have van : read55 h r P81 = 0 := by
    change (realInclusion m.a)^3 * read55 h r originalP59 = 0
    have van : read55 h r originalP59=0 := rowP_zero h r rows
    rw [van,mul_zero]
  rw [van,mul_zero,zero_sub,mul_neg] at pp
  have a := pp.neg
  rw [neg_neg,neg_zero,readP2j] at a
  unfold Tiny134
  convert a using 1
  have hn := g.ne
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower
