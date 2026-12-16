import FifthW4n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K} {p α : ℝ} {w : ResidueField O}

theorem reducedP5 (co : ConstantsIn O) (sys : Drift4d.System O M r σ)
    (fit : Drift4d.Fits O σ (realInclusion p)) (ha : σ 2 = realInclusion α)
    (hK : σ 5=3*σ 4) (hw : Reduces O (σ 11) w) :
    Reduces O (pc.eval σ/(σ 9*σ 10)) (putConstant co (α:ℂ)*w*putConstant co (p:ℂ)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have lead := Face4h.lead co fit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_,_,nd,_,_,rd,_⟩ := sys
  have rf : force140 σ/2=σ 2*σ 11*σ 10 := by
    rw [force140,hK]
    ring
  rw [rf] at lead
  have ra : Reduces O (σ 2) (putConstant co (α:ℂ)) := by rw [ha];exact co.specialize _
  have rp : Reduces O (realInclusion p) (putConstant co (p:ℂ)) := co.specialize _
  have f := (lead.div rd nd).add ((ra.mul hw).mul rp)
  rw [zero_div,zero_add,sub_div,
    show realInclusion p*(σ 2*σ 11*σ 10)/σ 10 = σ 2*σ 11*realInclusion p by
      rw [←mul_assoc,mul_div_cancel_right₀ _ (rd.nonzero nd),mul_comm],
    sub_add_cancel,div_div] at f
  exact f

theorem proxP5 (co : ConstantsIn O) (sys : Drift4d.System O M r σ)
    (fit : Drift4d.Fits O σ (realInclusion p)) (ha : σ 2 = realInclusion α)
    (hK : σ 5=3*σ 4) (hw : Reduces O (σ 11) w) :
    Reduces O (pc.eval σ/(σ 9*σ 10)-σ 2*σ 11*realInclusion p) 0 := by
  have ra : Reduces O (σ 2) (putConstant co (α:ℂ)) := by rw [ha];exact co.specialize _
  have rp : Reduces O (realInclusion p) (putConstant co (p:ℂ)) := co.specialize _
  simpa only [sub_self] using (reducedP5 co sys fit ha hK hw).sub ((ra.mul hw).mul rp)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

