import Tables2uI
import Net2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

theorem reconstructAI {ν : ℕ → K} (v : Env2v O ν) :
    ∃ qr qd qh : K, Mod O (table ν)
      (inside (table ν 4) (NAI ν 4 dU0) (NAI ν 5 dU1) (NAI ν 5 h2s) (NAI ν 9 f2s) qr qd qh)
      residueAI := by
  have e := env v
  obtain ⟨r,d,h,f⟩ := tablesAI v
  obtain ⟨qr,g⟩ := verifyRAI e r
  obtain ⟨qd,j⟩ := verifyDAI e d
  obtain ⟨qh,k⟩ := verifyHAI e h
  let σ := table ν
  have a := (lift e ((Correct.lit σ 256).mul ((Correct.atom σ 4).power 5))).mul f e
  have b := (lift e (Correct.lit σ 144)).mul g e
  have c := (lift e (Correct.lit σ 72)).mul j e
  have eq := a.plus (b.plus (c.plus k)).neg
  rw [Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat] at eq
  refine ⟨qr,qd,qh,?_⟩
  rw [←mergeAI]
  exact eq

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
