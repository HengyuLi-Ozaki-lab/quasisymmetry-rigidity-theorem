import NoUnitW1g
import DriftW1g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

def PoleW1g : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 → U h∈O →
    (∀ μ : K, μ ∈ O → μ*X h ∈ O → LogW1e h O μ) ∧
    ((X h∈O ∧ ¬Reduces O (δ (W h)) 0) ∨
      (X h∉O ∧ Reduces O (U h) 0 ∧ Tangent69 h O (X h)⁻¹ ∧
        Still75 h O (X h)⁻¹ ∧ SlopesW1g h O (X h)⁻¹))

theorem poleW1g (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (c : CurvatureTwo h) : PoleW1g h := by
  intro O base st iu
  have fin := c.2.2
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have bound (μ : K) (hm : μ∈O) (hx : μ*X h∈O) :=
    logBoundW1g h base st hm hx iu fin
  refine ⟨bound,?_⟩
  by_cases reg : X h∈O
  · exact .inl ⟨reg,driftW1g h r rows tw fin base st (bound _ O.one_mem (by rwa [one_mul]))⟩
  have ctrl : Controlled67 h O := fun μ hm hx _ => bound μ hm hx
  obtain ⟨η,g⟩ := tangent69 h ctrl (.inl reg)
  have dw := smulW1f g.tiny (regularW1g h base st iu)
  have all := stillW1g h fin base st g.log dw
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have du := all _ (ll (first_coords h).2.2.1) iu
  obtain ⟨e,p⟩ := g.pivot.resolve_right (by
    rintro ⟨_,q⟩
    rw [q] at du
    exact zero_ne_one (du.unique (Reduces.one O)))
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [q,p]
    exact (Reduces.one O).neg
  have sl : SlopesW1g h O η := by
    intro z hz nz iz t rt
    exact slope75 (D:=δ) fin.1 fin.2.1 base (inv_ne_zero nk) st (baseW1g h)
      (baseStillW1g h base dw) g.log all dt hz nz iz rt
  refine .inr ⟨reg,?_,e ▸ g,e ▸ all,e ▸ sl⟩
  have nw : W h≠0 := by intro e;rw [e] at tw;exact tw isAlgebraic_zero
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  obtain ⟨w,nw',hw⟩ := base_unit67 base ⟨_,mw⟩ (fun t => nw (congrArg Subtype.val t))
  have hu := Reduces.self (⟨_,iu⟩:O)
  have zero : residue O (⟨_,iu⟩:O) = 0 := by
    by_contra nv
    exact noUnitW1g h r rows co st hw nw' hu nv g all p sl
  rwa [zero] at hu

end QSR.Integration.Ord.AxisField.Lower
