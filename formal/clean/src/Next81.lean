import Assembly80

/-! Fifth derivatives on the rotating branch. To differentiate the
relations J = d f and t = p f, compare products with exactly the same
weight. No derivative of a normalizing factor is needed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

private theorem product81 (g : Tangent69 h O η)
    {A B C N z : K} {d f x y : ResidueField O}
    (u : Pair74 h O η A x y) (v : Pair74 h O η B f (d*f))
    (one : Pair74 h O η N 1 d) (eq : C*N = A*B)
    (mz : z ∈ intrinsic h) (hr : Reduces O (C*z) (x*f)) :
    Reduces O (C*η*δ z) (y*f) := by
  have mem : C*η*δ z ∈ O := by
    simpa only [pow_one,Function.iterate_one] using mult_jet70 h g mz (as_member hr) 1
  let r := residue O (⟨_,mem⟩ : O)
  have rr : Reduces O (C*η*δ z) r := Reduces.self (⟨_,mem⟩ : O)
  have a : Pair74 h O η C (x*f) r := ⟨z,mz,hr,rr⟩
  have b := a.mul one
  rw [eq,mul_one,one_mul] at b
  have e := Pair74.unique79 g b (u.mul v)
  have ex : r = y*f := by linear_combination e
  rwa [← ex]

theorem fifth81 (g : Tangent69 h O η) (nx : X h ≠ 0)
    {s p d f : ResidueField O}
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d)
    (hf : Reduces O ((X h)⁻¹*η^2*((k h)⁻¹*δ^[3] (k h))) f)
    (hz : Reduces O ((X h)⁻¹*η^3*((k h)⁻¹*δ^[4] (k h))) (d*f))
    (hp : Reduces O (η*δ (δ (W h))) p)
    (hq : Reduces O (η^2*δ (δ (δ (W h)))) (s*f))
    (ht : Reduces O (η^3*δ (δ (δ (δ (W h))))) (p*f)) :
    Reduces O ((X h)⁻¹*η^4*((k h)⁻¹*δ^[5] (k h))) (f^2) ∧
      Reduces O (η^4*δ^[5] (W h)) (s*f^2) := by
  let N := (X h)⁻¹*(k h)⁻¹
  have e0 : N*δ (k h) = 1 := by
    rw [show N = (X h)⁻¹*(k h)⁻¹ from rfl,mul_assoc,mul_comm (k h)⁻¹,
      ← div_eq_mul_inv]
    exact inv_mul_cancel₀ nx
  have e1 : Reduces O (N*η*δ^[2] (k h)) d := by
    convert hd using 1
    unfold N
    ring
  have e2 : Reduces O (N*η^2*δ^[3] (k h)) f := by
    convert hf using 1
    unfold N
    ring
  have e3 : Reduces O (N*η^3*δ^[4] (k h)) (d*f) := by
    convert hz using 1
    unfold N
    ring
  have one : Pair74 h O η N 1 d := by
    refine ⟨δ (k h),(seeds δ (k h) (j h) 1).1,?_,e1⟩
    rw [e0]
    exact Reduces.one O
  have first : Pair74 h O η (N*η) d f := by
    refine ⟨δ^[2] (k h),(seeds δ (k h) (j h) 2).1,e1,?_⟩
    rw [mul_assoc N η η,← sq]
    exact e2
  have second : Pair74 h O η (N*η^2) f (d*f) := by
    refine ⟨δ^[3] (k h),(seeds δ (k h) (j h) 3).1,e2,?_⟩
    rw [mul_assoc N (η^2) η,← pow_succ]
    exact e3
  have le : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have m₀ := le (first_coords h).2.1
  have m₂ := intrinsic_stable h _ (intrinsic_stable h _ m₀)
  have m₄ := intrinsic_stable h _ (intrinsic_stable h _ m₂)
  have p₁ : Pair74 h O η η p (s*f) := by
    refine ⟨_,m₂,hp,?_⟩
    rw [← sq]
    exact hq
  constructor
  · have a := product81 h g first second one (C:=N*η^3) (by ring)
      (seeds δ (k h) (j h) 4).1 e3
    rw [mul_assoc N (η^3) η,← pow_succ,← sq f] at a
    change Reduces O (N*η^4*δ^[5] (k h)) (f^2) at a
    convert a using 1
    unfold N
    ring
  · have a := product81 h g p₁ second one (C:=η^3) (by ring) m₄ ht
    rw [← pow_succ, mul_assoc s f f,← sq f] at a
    exact a

set_option linter.unusedVariables false in
theorem next81 (co : ConstantsIn O) (g : Tangent69 h O η)
    (sm : Reduces O (η*X h) 0) (nx : X h ≠ 0)
    {w b s p d f l : ResidueField O}
    (hw : Reduces O (W h) w) (mw : δ (W h) ∈ O) (nb : b ≠ 0)
    (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d)
    (hf : Reduces O ((X h)⁻¹*η^2*((k h)⁻¹*δ^[3] (k h))) f)
    (hz : Reduces O ((X h)⁻¹*η^3*((k h)⁻¹*δ^[4] (k h))) (d*f))
    (hs : Reduces O (S74 h) s) (ds : Reduces O (η*δ (S74 h)) p)
    (hp : Reduces O (η*δ (δ (W h))) p)
    (hq : Reduces O (η^2*δ (δ (δ (W h)))) (s*f))
    (ht : Reduces O (η^3*δ (δ (δ (δ (W h))))) (p*f))
    (hl : Reduces O (δ η) l) (rate : l = -d)
    (acc : (2*putConstant co (m.a:ℂ)/b)^2*f+p^2=0) :
    Reduces O ((X h)⁻¹*η^4*((k h)⁻¹*δ^[5] (k h))) (f^2) ∧
      Reduces O (η^4*δ^[5] (W h)) (s*f^2) :=
  fifth81 h g nx hd hf hz hp hq ht

end QSR.Integration.Ord.AxisField.Lower
