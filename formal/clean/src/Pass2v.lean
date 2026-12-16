import Agree2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open PackT.Scale2s

theorem pass2v (r : Remaining) (g : Env2v O (nu2v h r s))
    (integ : Integral2q h O s) (jets : Chart2q h s) (test : Finite2v) :
    Certificate2t h r O s := by
  let ν := nu2v h r s
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let S := algebraMap ℂ K s
  let β := S*T*(z2g h s)⁻¹-4*(P+2)
  let θ := 4*(P+2)+η*(η⁻¹*β)
  have a := agree2v r g integ jets
  obtain ⟨se,ae,_⟩ := factor2v r g
  change 2*ν 3 = S at se
  change ν 11 * ν 3 = realInclusion m.a at ae
  obtain ⟨_,_,_,_,_,_,_,_,nt,_,_,_,ze⟩ := integ
  have zz : 2*ν 3*ν 2/ν 4 = θ := by
    rw [se,div_eq_iff g.nz]
    change S*T = θ*z2g h s
    exact ((eq_div_iff nt).mp ze).symm.trans (mul_comm _ _)
  obtain ⟨qr,qd,qh,Y,my,eq⟩ := test O ν g
  rw [zz,se,ae] at eq
  dsimp only at eq
  change Agrees2v (jet2v ν) _ at a
  rw [sum_agree2v a (ν 0) (ν 2) (realInclusion m.a) _ _ acceptR,
    sum_agree2v a (ν 0) (ν 2) (realInclusion m.a) _ _ acceptD,
    sum_agree2v a (ν 0) (ν 2) (realInclusion m.a) _ _ acceptH,
    sum_agree2v a (ν 0) (ν 2) (realInclusion m.a) _ _ acceptF] at eq
  exact ⟨qr,qd,qh,Y,my,eq⟩

end QSR.Integration.Ord.AxisField.Lower
