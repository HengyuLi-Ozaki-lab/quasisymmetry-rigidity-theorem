import Taylor2r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e w d : ResidueField O} {s : ℂ}

noncomputable def Laurent2r (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let f := algebraMap ℂ K
  let G := (f s)^2*T^3
  let D := 4*(P+2)
  let Y := 2*(P+2)^2*(η^4 * readW0q h r PackT.rhs2o)
  let z := D+η*(η⁻¹*β)
  let R := G*z^3*(η^2*Y)
  let f3 := H32r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  let f4 := H42r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  let f5 := H52r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  Tiny134 O (η^5) (η^3*R - η^3*f3 - η^4*f4 - η^5*f5)

theorem cut2r (r : Remaining) (face : FaceW2 h O co v t p c q e)
    (hw : Reduces O (W h) w) (g : Tangent69 h O (X h)⁻¹)
    (integral : Integral2q h O s) (input : Laurent2r h r O s) : Cut2q h r O s := by
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let f := algebraMap ℂ K
  let G := (f s)^2*T^3
  let D := 4*(P+2)
  let Y := 2*(P+2)^2*(η^4 * readW0q h r PackT.rhs2o)
  let z := D+η*(η⁻¹*β)
  let R := G*z^3*(η^2*Y)
  obtain ⟨mx,my,mb,_⟩ := integral
  exact taylor2r η R (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) g.ne g.tiny
    (co _) (co _) (co _) (co _) (co _) (co _) (co _) (co _)
    (O.toSubring.add_mem (as_member face.curvature) (show (2:K) ∈ O by simpa only [map_ofNat] using co (2:ℂ)))
    (as_member face.speed) (as_member hw) mx my mb input

end QSR.Integration.Ord.AxisField.Lower
