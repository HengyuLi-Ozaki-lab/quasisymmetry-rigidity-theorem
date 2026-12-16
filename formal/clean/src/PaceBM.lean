import RateGBJ
import RateBBJ
import RateCBJ
import RateFBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {O : ValuationSubring K} {ω : ℕ → K} {R : K}

theorem paceFrameBM (m : ∀ j, ω j∈O) (sq : ω 0^2= -1)
    (nr : ω 13≠0) (nR : R≠0) (sR : Reduces O R 0)
    (r : ω 13/R∈O) (t : ω 18/R∈O) :
    Frame O ω (fun j => if j=13 ∨ j=18 then 2 else 0) 13 (ω 13/R) R := by
  refine ⟨nR,div_ne_zero nr nR,r,sR,sq,?_⟩
  intro j _
  by_cases h : j=13
  · subst j
    change ω 13^2/((ω 13/R)^2*R^2)∈O
    rw [←mul_pow,div_mul_cancel₀ _ nR,div_self (pow_ne_zero 2 nr)]
    exact O.one_mem
  by_cases f : j=18
  · subst j
    change ω 18^2/((ω 13/R)^0*R^2)∈O
    rw [pow_zero,one_mul,←div_pow]
    exact O.pow_mem t _
  simp only [mark,h,f,false_or,if_false,pow_zero,one_mul,div_one]
  exact O.pow_mem (m j) _

theorem onePaceBM (c : Frame O ω (fun j => if j=13 ∨ j=18 then 2 else 0) 13 (ω 13/R) R)
    {p q : Form65}
    (test : check (fun j => if j=13 ∨ j=18 then 2 else 0) 13 2 2
      (subHW1j (mapForm pace p) (.mul (powHW1j (.atom 13) 2) q))=true) :
    Tiny134 O (ω 13^2) (p.eval (fun j=>(pace j).eval ω)-ω 13^2*q.eval ω) := by
  have t := c.sound test
  rwa [←mul_pow,div_mul_cancel₀ _ c.nr,subHW1j_eval,evalMap,
    mul_evalHW1j,powHW1j_eval,atom_evalHW1j] at t

theorem atPace (m : ∀ j, ω j∈O) (sq : ω 0^2= -1)
    (nr : ω 13≠0) (sr : Reduces O (ω 13) 0) (nt : ω 18≠0) (st : Reduces O (ω 18) 0) :
    Tiny134 O (ω 13^2) (bodyG.eval (fun j=>(pace j).eval ω)-ω 13^2*kickG.eval ω) ∧
    Tiny134 O (ω 13^2) (bodyB.eval (fun j=>(pace j).eval ω)-ω 13^2*kickB.eval ω) ∧
    Tiny134 O (ω 13^2) (bodyC.eval (fun j=>(pace j).eval ω)-ω 13^2*kickC.eval ω) ∧
    Tiny134 O (ω 13^2) (bodyF.eval (fun j=>(pace j).eval ω)-ω 13^2*kickF.eval ω)
    := by
  have frame : ∃ S : K,
      Frame O ω (fun j => if j=13 ∨ j=18 then 2 else 0) 13 (ω 13/S) S := by
    by_cases g : ω 13/ω 18∈O
    · exact ⟨_,paceFrameBM m sq nr nt st g (by rw [div_self nt];exact O.one_mem)⟩
    · have t := (swapTiny g).2
      exact ⟨_,paceFrameBM m sq nr nr sr (by rw [div_self nr];exact O.one_mem) (as_member t)⟩
  obtain ⟨S,u⟩ := frame
  exact ⟨onePaceBM u rateG,onePaceBM u rateB,onePaceBM u rateC,onePaceBM u rateF⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
