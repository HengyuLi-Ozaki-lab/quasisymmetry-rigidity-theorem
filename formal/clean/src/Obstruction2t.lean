import Clear2t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 32000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e w d : ResidueField O} {s : ℂ}


noncomputable def Certificate2t (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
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
  let z := D+η*(η⁻¹*β)
  let f3 := H32r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  let f4 := H42r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  let f5 := H52r (f (m.a:ℂ)) (f (m.b:ℂ)) (f (m.lam:ℂ)) (f (r.K₀:ℂ))
    (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
    (P+2) T (W h) (η⁻¹*x) (η⁻¹*y) (η⁻¹*β) z
  let L := PackT.Scale2s.normalized (symbolW0q h r) η
  ∃ qr qd qh y : K, y ∈ O ∧
    weighted2t η (P+2) G z (realInclusion m.a) T
      (L 4 PackT.dU0) (L 5 PackT.dU1) (L 5 PackT.h2s) (L 9 PackT.f2s) qr qd qh f3 f4 f5 = η^6*y

theorem recover2t (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (g : Tangent69 h O (X h)⁻¹) (integ : Integral2q h O s)
    (test : Certificate2t h r O s) : Laurent2r h r O s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,it,nt,_⟩ := integ
  obtain ⟨nz,unit⟩ := unit2t (m:=m) co m.a_ne nt it
  obtain ⟨qr,qd,qh,y,my,hy⟩ := test
  exact clear2t g.ne g.tiny nz unit (PackT.Scale2s.val2s r rows (X h)⁻¹)
    (qr:=qr) (qd:=qd) (qh:=qh) ⟨y,my,hy⟩

theorem obstruction2t (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (g : Tangent69 h O (X h)⁻¹) (integ : Integral2q h O s)
    (bad : ¬Laurent2r h r O s) : ¬Certificate2t h r O s :=
  fun test => bad (recover2t r rows co g integ test)

end QSR.Integration.Ord.AxisField.Lower
