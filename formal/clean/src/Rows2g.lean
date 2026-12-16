import Check2g
import Lift2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

def x2g := X h - W h
def y2g := k h^2 * S74 h
def z2g (s : ℂ) := y2g h - algebraMap ℂ K s * x2g h

theorem read2g (r : Remaining) :
    read55 h r xCode2g = x2g h ∧ read55 h r yCode2g = y2g h := by
  obtain ⟨p,q,t,_⟩ := readS74 h r
  change read55 h r X74 - read55 h r W74 = _ ∧ k h^2 * read55 h r s73 = _
  rw [p,q,t]
  exact ⟨rfl,rfl⟩

theorem small2g (r : Remaining) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    (n d : ℕ) (rem : Term55) (cert : check70 (2*d) n d (Pack.runCode rem) = true) :
    Reduces O (η^n * read55 h r rem) 0 := by
  have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have lt : (k h)⁻¹^2/(k h)⁻¹^2 ∈ O := by rw [div_self ne];exact O.one_mem
  have le : η/(k h)⁻¹^2 ∈ O := by rw [inv_pow,div_inv_eq_mul];exact ht
  have val := low70 h r co st g.tiny ne lt le (slots70 h r co st g hw hu) _ n d rem cert
  rwa [pow_mul,mul_div_cancel_left₀ _ (pow_ne_zero d ne)] at val

theorem rows2g (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O) (s : ℂ) :
    let x := x2g h
    let z := z2g h s
    let a := realInclusion m.a
    let b := algebraMap ℂ K s
    Reduces O (η^3*formP2g (k h^2) a (W h) (X h) x (δ x) (δ (δ x))
      (b*x+z) (b*δ x+δ z) (b*δ (δ x)+δ (δ z))) 0 ∧
    Reduces O (η^4*formH2g (k h^2) a (W h) x (δ x) (δ (δ x)) (δ (δ (δ x)))
      (b*x+z) (b*δ x+δ z) (b*δ (δ x)+δ (δ z)) (b*δ (δ (δ x))+δ (δ (δ z)))) 0 := by
  intro x z a b
  have pp := small2g h r co st g hw hu ht 3 2 remP2g checkP2g
  have hh := small2g h r co st g hw hu ht 4 3 remH2g checkH2g
  have hp : read55 h r P81 = 0 := by
    change a^3 * read55 h r originalP59 = 0
    have hv : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [hv,mul_zero]
  change Reduces O (η^3*(read55 h r P81-read55 h r (.add topP2g secondP2g))) 0 at pp
  change Reduces O (η^4*(read55 h r HP74-read55 h r (.add topH2g secondH2g))) 0 at hh
  rw [hp,zero_sub,mul_neg,← neg_zero] at pp
  rw [vanish74 h r rows,zero_sub,mul_neg,← neg_zero] at hh
  have hx : b*x+z=y2g h := add_sub_cancel _ _
  have aux (u v w : K) (eq : b*u+v=w) : b*δ u+δ v=δ w := by
    rw [← eq, map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ b = 0 from Derivation.map_algebraMap _ _,mul_zero,add_zero]
  have h1 := aux _ _ _ hx
  have h2 := aux _ _ _ h1
  have h3 := aux _ _ _ h2
  obtain ⟨cx,cy⟩ := read2g h r
  obtain ⟨_,xx,ww,_⟩ := readS74 h r
  change read55 h r xCode2g = x at cx
  rw [hx,h1,h2,h3,← cx,← cy,← xx,← ww]
  exact ⟨by simpa only [neg_neg] using pp.neg,by simpa only [neg_neg] using hh.neg⟩

end QSR.Integration.Ord.AxisField.Lower
