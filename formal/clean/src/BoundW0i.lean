import UnitW0i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

def Bounded0i : Prop := ∀ O : ValuationSubring K, ConstantsIn O →
  k h ∉ O → W h ∈ O → U h ∈ O → Reduces O (U h) 0

theorem bounded0i (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) : Bounded0i h := by
  intro O co out iw iu
  by_cases reg : X h ∈ O
  · exact (regularPoleW0 h r rows l2 f rank co out reg).2.2.1
  obtain ⟨t,e,_,small⟩ := pole_inverse out
  have st : Reduces O (k h)⁻¹ 0 := ⟨t,eq_inv_of_mul_eq_one_left e,small⟩
  have gen := l2.trans f.second_tuple_layer
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have clock (μ : K) (hx : μ*X h ∈ O) := pole_clockW0 gen rank co mk out
    (show μ*δ (k h)/k h ∈ O by rw [mul_div_assoc];exact hx)
  have ctrl : Controlled67 h O := fun μ _ hx _ => (clock μ hx).1
  obtain ⟨η,g⟩ := tangent69 h ctrl (.inl reg)
  have all : Still75 h O η := (clock η g.x).2
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have du := all _ (ll (first_coords h).2.2.1) iu
  obtain ⟨_,p⟩ := g.pivot.resolve_right (by
    rintro ⟨_,q⟩
    rw [q] at du
    exact zero_ne_one (du.unique (Reduces.one O)))
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have fin := pole_finiteW0 gen rank co mk out
  have inc (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (η * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [q,p]
    exact (Reduces.one O).neg
  have sl : SlopesW1g h O η := by
    intro z hz nz iz y rt
    exact slope75 (D:=δ) fin.1 fin.2.1 inc (inv_ne_zero nk) st rfl de g.log all dt hz nz iz rt
  have hu := Reduces.self (⟨_,iu⟩:O)
  have zero : residue O (⟨_,iu⟩:O) = 0 := by
    by_contra nv
    exact noUnit0i h r rows co st (Reduces.self (⟨_,iw⟩:O)) hu nv g all p sl
  rwa [zero] at hu

end QSR.Integration.Ord.AxisField.Lower
