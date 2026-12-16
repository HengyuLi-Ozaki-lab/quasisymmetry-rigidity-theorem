import MultAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem feed {s w t A L₀ : ResidueField O} (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : η*X h=1) (hw : Reduces O (W h) w)
    (ht : Reduces O (η*k h^2) t) (nt : t≠0) (hy : Reduces O (η*y2g h) s)
    (lP : Lin O ρ (η^2*δ (x2g h)) (2/3) (2/3) A)
    (le : Lin O ρ η 0 0 L₀) :
    Pair74 h O η 1 w 0 ∧ Lin O ρ (η^2*δ (X h)) (2/3) (2/3) A ∧
      Lin O ρ (η*x2g h) 1 1 (-w*L₀) := by
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := lo (first_coords h).2.1
  have mc : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
  have idw : δ (W h)∈O := by
    have eq : δ (W h)=(η*y2g h)*(η*k h^2)⁻¹-W h^2-q68 h := by
      have nk : k h≠0 := inc_ne (curvature_nonzero h)
      have ne := g.ne
      unfold y2g S74
      field_simp
      ring
    rw [eq]
    exact O.toSubring.sub_mem (O.toSubring.sub_mem
      (O.toSubring.mul_mem (as_member hy) (as_member (ht.inv nt))) (O.pow_mem (as_member hw) 2)) mc
  have dw : Reduces O (η*δ (W h)) 0 := by
    simpa only [zero_mul] using g.tiny.mul (Reduces.self (⟨_,idw⟩ : O))
  refine ⟨⟨_,mw,by rwa [one_mul],by rwa [one_mul]⟩,⟨?_,lP.refv,?_⟩,⟨?_,Reduces.one O,?_⟩⟩
  · convert lP.actual.add (g.tiny.mul dw) using 1
    · unfold x2g
      rw [map_sub]
      ring
    · ring
  · convert lP.step.add (le.step.mul dw) using 1
    · unfold x2g
      rw [map_sub]
      ring
    · ring
  · rw [x2g,mul_sub,hx]
    convert (Reduces.one O).sub (g.tiny.mul hw) using 1
    ring
  · rw [x2g,mul_sub η,hx]
    convert hw.neg.mul le.step using 1
    ring

end QSR.Integration.Ord.AxisField.Lower.CrossAF
