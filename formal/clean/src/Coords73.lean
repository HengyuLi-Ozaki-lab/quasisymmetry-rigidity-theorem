import Rate73
import Jets70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

include hx hy hd he in
theorem xy73 :
    Rate73 h O η 1 x (4*x^2-6*x*y+8*y^2) ∧ Rate73 h O η 1 y (2*x*y-2*y^2) := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mu := l (first_coords h).2.2.1
  have my : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
  exact ⟨⟨_,mx,by rw [pow_one]; exact hx,hd⟩,⟨_,my,by rw [pow_one]; exact hy,he⟩⟩

include co hu hx hy hd he in
theorem sRate73 : Rate73 h O η 0 (-2*v) ((-2*v)*(y-2*x)) := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.1
  have p : Rate73 h O η 0 v (v*(y-2*x)) :=
    ⟨_,mx,by rw [pow_zero,one_mul];exact hu,by rw [pow_one];exact (u70 h co hu hx hy hd he).1⟩
  obtain ⟨z,m,a,b⟩ := p.mulN 2
  refine ⟨-z,neg_mem m,?_,?_⟩
  · rw [mul_neg,neg_mul]
    exact a.neg
  rw [map_neg,mul_neg,neg_mul,neg_mul,mul_assoc]
  exact b.neg

include hw in
theorem wRate73 (tan : Tangent69 h O η) (m : δ (W h) ∈ O) : Rate73 h O η 0 w 0 := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have d := tan.tiny.mul (Reduces.self (⟨_,m⟩ : O))
  refine ⟨_,l (first_coords h).2.1,by rw [pow_zero,one_mul]; exact hw,?_⟩
  rw [pow_one]
  rwa [zero_mul] at d

include hx g in
theorem kSucc73 {n : ℕ} {a b : ResidueField O}
    (p : Rate73 h O η n a b) (m : Reduces O (η^n*((k h)⁻¹*δ^[n] (k h))) a) :
    Reduces O (η^(n+1)*((k h)⁻¹*δ^[n+1] (k h))) (b+x*a) := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have k0 : k h ∈ intrinsic h := l (first_coords h).1
  have kn : δ^[n] (k h) ∈ intrinsic h := (seeds δ _ _ n).1
  have e := (p.next g (mul_mem (inv_mem k0) kn) m).add (hx.mul m)
  change Reduces O (η^(n+1)*δ ((k h)⁻¹ * δ^[n] (k h)) + η*X h * _) _ at e
  rw [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul] at e
  rw [Function.iterate_succ_apply']
  convert e using 1
  change _ = _ + η * (δ (k h) / k h) * _
  simp only [div_eq_mul_inv,pow_succ]
  ring

end QSR.Integration.Ord.AxisField.Lower
