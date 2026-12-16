import Drift74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η*X h) x) (hy : Reduces O (η*y68 h) 0)
    (hd : Reduces O (η^2*δ (X h)) (4*x^2)) (he : Reduces O (η^2*δ (y68 h)) 0)
    {l : K} {u₀ f : ResidueField O}
    (ra : Reduces O (η/l) u₀) (rb : Reduces O ((k h)⁻¹/l) f)

include co g hw hx hd ra rb in
theorem motion74 (dw : δ (W h) ∈ O) :
    let N := (η/l)^4
    let a := putConstant co (m.a:ℂ)
    let c := a * putConstant co (m.b:ℂ)
    let P := a^2*(u₀*f*x)^2
    let Q := a^2*(f*x)^4
    Pair74 h O η 1 w 0 ∧ Pair74 h O η 1 c 0 ∧ Pair74 h O η N (u₀^4) 0 ∧
    Pair74 h O η N P (6*x*P) ∧ Pair74 h O η N Q (12*x*Q) := by
  intro N a c P Q
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mk := lo (first_coords h).1
  have mw := lo (first_coords h).2.1
  have wp : Pair74 h O η 1 w 0 := by
    have d := g.tiny.mul (Reduces.self (⟨_,dw⟩ : O))
    exact ⟨_,mw,by rw [one_mul];exact hw,by rw [one_mul];rwa [zero_mul] at d⟩
  have av : Pair74 h O η 1 a 0 := Pair74.cst co _
  have cv : Pair74 h O η 1 c 0 := av.fixed (Pair74.cst co _)
  have uv : Pair74 h O η N (u₀^4) 0 := by
    exact ⟨1,one_mem _,by rw [mul_one];exact ra.pow 4,by rw [Derivation.map_one_eq_zero,mul_zero];exact Reduces.zero O⟩
  have ep : Pair74 h O η (η/l) u₀ 0 := by
    exact ⟨1,one_mem _,by rw [mul_one];exact ra,by rw [Derivation.map_one_eq_zero,mul_zero];exact Reduces.zero O⟩
  have tp : Pair74 h O η (1/l) f (-x*f) := by
    refine ⟨_,inv_mem mk,?_,?_⟩
    · rw [one_div,mul_comm,← div_eq_mul_inv];exact rb
    rw [Derivation.leibniz_inv,smul_eq_mul]
    convert hx.neg.mul rb using 1
    change _ = -(η * (δ (k h) / k h)) * _
    simp only [div_eq_mul_inv]
    ring
  have xp : Pair74 h O η η x (4*x^2) := ⟨_,mx,hx,by rw [← pow_two];exact hd⟩
  have p := (ep.mul tp).mul xp
  have q := tp.mul xp
  have square := av.fixed av
  refine ⟨wp,cv,uv,?_,?_⟩
  · unfold N P
    convert square.times (p.mul p) using 1 <;> ring
  · unfold N Q
    convert square.times ((q.mul q).mul (q.mul q)) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
