import AgreeAI
import StripsAI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack PackT.U2 PackT.U2.GenI PackT.Scale2s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

def FourthAI (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let σ := table (nuAI h r s)
  let η := (X h)⁻¹
  ∃ c₀ c₁ c₂ : K, c₀∈O ∧ c₁∈O ∧ c₂∈O ∧
    PackT.Correct σ c₀ strip3AI ∧ PackT.Correct σ c₁ strip4AI ∧ PackT.Correct σ c₂ strip5AI ∧
    (c₀+η*c₁+η^2*c₂)/η^3 ∈ O

theorem from_stripsAI (r : Remaining) (rows : FieldRows h r)
    (g : Tangent69 h O (X h)⁻¹) (v : Env2v O (nuAI h r s))
    (height : (k h)⁻¹ ^ 6 * readW0q h r PackT.rhs2o ∈ O)
    (dep : let ν := nuAI h r s
      ∃ qr qd qh : K, PackT.U2.Mod O (table ν) (inside (table ν 4)
        (sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) 4 PackT.dU0.d PackT.dU0.p)
        (sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) 5 PackT.dU1.d PackT.dU1.p)
        (sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) 5 PackT.h2s.d PackT.h2s.p)
        (sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) 9 PackT.f2s.d PackT.f2s.p)
        qr qd qh) stripsAI) : FourthAI h r O s := by
  let ν := nuAI h r s
  let σ := table ν
  let η := (X h)⁻¹
  let T := η*k h^2
  let a := realInclusion m.a
  let F := readW0q h r PackT.rhs2o
  let Z := z2g h s
  obtain ⟨_,ae,_⟩ := factorAI r v
  change ν 11*ν 3 = realInclusion m.a at ae
  have agree := agreeAI r v (chartAI g v.nz)
  change Agrees2v (jet2vAI ν) _ at agree
  obtain ⟨qr,qd,qh,eq⟩ := dep
  rw [ae, sum_agree2v agree (ν 0) (ν 2) (realInclusion m.a) _ _ acceptR,
    sum_agree2v agree (ν 0) (ν 2) (realInclusion m.a) _ _ acceptD,
    sum_agree2v agree (ν 0) (ν 2) (realInclusion m.a) _ _ acceptH,
    sum_agree2v agree (ν 0) (ν 2) (realInclusion m.a) _ _ acceptF] at eq
  let L := normalized (symbolW0q h r) η
  change PackT.U2.Mod O σ (inside Z (L 4 PackT.dU0) (L 5 PackT.dU1) (L 5 PackT.h2s)
    (L 9 PackT.f2s) qr qd qh) stripsAI at eq
  obtain ⟨r₀,d₀,h₀,f₀⟩ := val2s r rows η
  unfold L at eq
  rw [r₀,d₀,h₀,f₀] at eq
  obtain ⟨_,j,ij,cj⟩ := eq (by decide +kernel)
  let y := (k h)⁻¹^6 * F
  let U := 256*Z^5*(T^5*a^3)*(T^3*y)+j
  have iT : T∈O := v.mem 2
  have iZ : Z∈O := v.mem 4
  have ia : a∈O := v.co _
  have iU : U∈O := O.toSubring.add_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem O.toSubring 256)
      (O.toSubring.pow_mem iZ 5)) (O.toSubring.mul_mem (O.toSubring.pow_mem iT 5)
      (O.toSubring.pow_mem ia 3))) (O.toSubring.mul_mem (O.toSubring.pow_mem iT 3) height)) ij
  have hh : T^3*y = η^3*F := by
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    unfold y T
    field_simp
    <;> ring
  apply strip_evaluation (σ:=σ) (env v) g.ne _ iU
  change PackT.Correct σ (η^6*U) stripsAI
  change PackT.Correct σ (inside Z 0 0 0 (T^5*a^3*η^9*F) qr qd qh + η^6*j) stripsAI at cj
  convert cj using 1
  unfold U inside
  rw [hh]
  ring

end QSR.Integration.Ord.AxisField.Lower
