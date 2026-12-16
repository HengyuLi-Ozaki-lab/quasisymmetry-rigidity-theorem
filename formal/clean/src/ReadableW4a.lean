import JetsW4a
import SolvedW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K}

def trialX0W4a (σ : ℕ → K) :=
  let A := σ 9
  let z := σ 13
  let r := rhoW4a σ
  let G := force140 σ
  A*G+A^2*jHW4a.eval σ+A*z*(3*r^2-G-3*r*σ 11)
def trialV0W4a (σ : ℕ → K) :=
  let A := σ 9
  let z := σ 13
  let r := rhoW4a σ
  let G := force140 σ
  0-(A*G)-A^2*jHW4a.eval σ+A*z*(-3*r^2+G+r*σ 11)
def trialB0W4a (σ : ℕ → K) :=
  let A := σ 9
  let z := σ 13
  let r := rhoW4a σ
  let G := force140 σ
  A*G+A^2*(jHW4a.eval σ-G^2)+A*z*(2*r^2-2*r*σ 11)
def trialB1W4a (σ : ℕ → K) :=
  let A := σ 9
  let z := σ 13
  let r := rhoW4a σ
  let G := force140 σ
  0-(2*A*G)-A^2*(2*jHW4a.eval σ+G^2)-A*z*(4*G+8*r*σ 11+10*r^2)

theorem trialX0okW4a (σ : ℕ → K) :
    targetX0W4a.eval σ = coreX140.eval σ - trialX0W4a σ := by
  simp only [targetX0W4a,trialX0W4a,rhoW4a,force140,jHW4a,coreX140,Form65.eval]
  push_cast
  ring

theorem trialV0okW4a (σ : ℕ → K) :
    targetV0W4a.eval σ = coreV140.eval σ - trialV0W4a σ := by
  simp only [targetV0W4a,trialV0W4a,rhoW4a,force140,jHW4a,coreV140,Form65.eval]
  push_cast
  ring

theorem trialB0okW4a (c : Base139 O σ) :
    targetB0W4a.eval σ = coreB140.eval σ - trialB0W4a σ := by
  simp only [targetB0W4a,trialB0W4a,rhoW4a,force140,jHW4a,coreB140,Form65.eval]
  push_cast
  ring_nf
  simp only [c.sq]
  ring

theorem trialB1okW4a (c : Base139 O σ) :
    targetB1W4a.eval σ = 4*coreB140.eval σ - trialB1W4a σ := by
  simp only [targetB1W4a,trialB1W4a,rhoW4a,force140,jHW4a,coreB140,Form65.eval]
  push_cast
  ring_nf
  simp only [c.sq]
  ring

end QSR.Integration.Ord.AxisField.Lower
