import FourthW4l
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
variable {σ : ℕ → K} {R : Subring K} {p α : ℝ}

theorem profile4
    (h : Setup O M r (σ 9) (base σ) (σ 10) R)
    (c : Base139 O σ) (sys : Drift4d.System O M r σ)
    (fit : Drift4d.Fits O σ (realInclusion p))
    (slow : Slow R r (σ 9) (base σ) (Drift4d.quadE σ (realInclusion p)))
    (ha : σ 2 = realInclusion α)
    (sig : ∃ u∈R, ∃ v∈R,
      (base σ)^4 * Face4h.candidate.eval (Face4h.chart σ) +
      (base σ)^5 * ((σ 9)^2*(σ 10)^2*v) = (σ 9)^3*(σ 10)^2*u) :
    Reduces O (Drift4d.quadE σ (realInclusion p)) 0 := by
  letI : CharZero (ResidueField O) := h.c.co.characteristic
  obtain ⟨u,hu,v,hv,eq⟩ := sig
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,d,na,_,nd,ra,_,rd,_⟩ := sys
  let k := -(384*(σ 2)^2)
  have ke : k=algebraMap ℂ K (-(384*(α:ℂ)^2)) := by
    unfold k
    rw [ha]
    change -(384*(algebraMap ℂ K (α:ℂ))^2) = _
    rw [map_neg,map_mul,map_pow,map_ofNat]
  have mk : k∈M := by rw [ke];exact M.algebraMap_mem _
  have dk : δ k=0 := by rw [ke,Derivation.map_algebraMap]
  have num : Reduces O 384 384 := by simpa using coef136 h.c.co 384
  have rk : Reduces O k (-(384*a^2)) := (num.mul (ra.pow 2)).neg
  have nk := neg_ne_zero.mpr (mul_ne_zero (by norm_num : (384:ResidueField O)≠0)
    (pow_ne_zero 2 na))
  apply h.mode4 slow hu mk dk rk nk
  have o : 768*rhoW4a σ*σ 11 ∈ O := O.mul_mem _ _
    (O.mul_mem _ _ (natCast_mem O.toSubring 768) (as_member (ra.mul rd))) (c.mem 11)
  have q := (Reduces.self (⟨_,o⟩ : O)).mul (Face4h.lead h.c.co fit)
  rw [mul_zero] at q
  apply regroup4 c.ng h.ne h.se (h.g.bounded _ hv) rd nd q eq
  rw [Face4h.readTarget σ (ra.nonzero na) c.ng (realInclusion p)]
  rw [show -(384*(rhoW4a σ)^2)=k*(σ 10)^2 by unfold k rhoW4a; ring]

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

