import SetupW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

noncomputable def candidate : Form65 :=
  (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 9) (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-384)))) (.add (.mul (.atom 6) (.lit (1536))) (.lit (-1536))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.lit (-1152))) (.mul (.atom 5) (.lit (384))))) (.mul (.atom 3) (.mul (.atom 7) (.lit (2304))))))) (.mul (.atom 3) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-384)))) (.add (.mul (.atom 6) (.lit (-768))) (.lit (3456))))) (.mul (.atom 3) (.mul (.atom 8) (.lit (1536)))))))) (.mul (.atom 11) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (-768))))))))) (.mul (.atom 15) (.mul (.atom 11) (.lit (-768))))))))

variable {O : ValuationSubring K} {σ : ℕ → K} {p : ℝ}

theorem readTarget (σ : ℕ → K) (na : σ 2 ≠ 0) (nA : σ 9 ≠ 0) (φ : K) :
    candidate.eval (chart σ)/(σ 9)^2 =
      -(384*(rhoW4a σ)^2)*quadE σ φ -
      768*rhoW4a σ*σ 11*(pc.eval σ/σ 9-φ*(force140 σ/2)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  norm_num [candidate,chart,back,Form65.eval,quadE,rhoW4a,force140]
  field_simp [na,nA]
  ring

theorem lead (co : ConstantsIn O) (fit : Drift4d.Fits O σ (realInclusion p)) :
    Reduces O (pc.eval σ/σ 9-realInclusion p*(force140 σ/2)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨γ,_,rg,h⟩ := fit
  have two : Reduces O 2 2 := by simpa using coef136 co 2
  rcases h with ⟨z,c,_⟩|⟨z,c,_⟩
  · rw [z,zero_mul,sub_zero]
    exact c.2.2.2
  · rw [z,one_mul]
    simpa only [sub_self] using c.2.2.2.sub (rg.div two (by norm_num))

theorem forceQuad {y z : ResidueField O} (co : ConstantsIn O)
    (c : Base139 O σ) (ra : Reduces O (σ 2) y) (ny : y ≠ 0)
    (rd : Reduces O (σ 10) z) (nz : z ≠ 0)
    (fit : Drift4d.Fits O σ (realInclusion p))
    (crit : Reduces O (candidate.eval (chart σ)/(σ 9)^2) 0) :
    Reduces O (quadE σ (realInclusion p)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r : Reduces O (rhoW4a σ) (y*z) := ra.mul rd
  rw [readTarget σ (ra.nonzero ny) c.ng (realInclusion p)] at crit
  have h := lead co fit
  have o : 768*rhoW4a σ*σ 11 ∈ O :=
    O.mul_mem _ _ (O.mul_mem _ _ (natCast_mem O.toSubring 768) (as_member r)) (c.mem 11)
  have a := crit.add ((Reduces.self (⟨_,o⟩ : O)).mul h)
  simp only [Subtype.coe_mk,sub_add_cancel,mul_zero,zero_add] at a
  have k : Reduces O 384 384 := by simpa using coef136 co 384
  have inv := (k.mul (r.pow 2)).neg
  have non := neg_ne_zero.mpr (mul_ne_zero (by norm_num : (384:ResidueField O)≠0)
    (pow_ne_zero 2 (mul_ne_zero ny nz)))
  have e := a.div inv non
  rwa [mul_div_cancel_left₀ _ (inv.nonzero non),zero_div] at e

open Polynomial

theorem restriction {w : ResidueField O} {i : ℂ} {a b l q i₀ i₁ i₂ : ℝ}
    (co : ConstantsIn O) (hw : Reduces O (σ 11) w)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion a) (hb : σ 3 = realInclusion b)
    (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q)
    (h₀ : σ 6 = realInclusion i₀) (h₁ : σ 7 = realInclusion i₁) (h₂ : σ 8 = realInclusion i₂)
    (ab : 0 < a*b) (sq : i^2 = -1) (pos : 0 ≤ p)
    (e : Reduces O (quadE σ (realInclusion p)) 0) :
    q=3*l ∧ i₁=0 ∧ i₀=b*l/2+(4*p-1)/6 ∧ i₂=a*l/2-a*(7-p)/(3*b) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  rw [quadLink hi ha hb hl hq h₀ h₁ h₂] at e
  simp only [Transport4c.Test,map_add,map_mul,aeval_C,aeval_X] at e
  apply Transport4c.slice ab sq pos
  apply Transport4c.quad tw
  exact ((co.specialize _).add (hw.mul ((co.specialize _).add (hw.mul (co.specialize _))))).unique e

end Face4h
end QSR.Integration.Ord.AxisField.Lower

