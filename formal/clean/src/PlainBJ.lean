import FixBJ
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

variable {O : ValuationSubring K} {ρ : K} {σ : ℕ → K}

theorem plain (v : At O σ ρ) (n : σ 9≠0) : Bound O σ ρ 1 1 := by
  have iv : σ 9/ρ^2∈O := v.val 9 (by decide)
  refine ⟨v,one_ne_zero,one_ne_zero,n,O.one_mem,by simpa using O.one_mem,
    by rwa [mul_one],by rwa [mul_one],?_⟩
  intro j hj
  by_cases g : j=9
  · subst j
    simp only [bare,markV,if_true,pow_zero,one_pow,one_mul,pow_one,div_self n]
    exact O.one_mem
  simp only [bare,markV,if_neg g,one_pow,pow_zero,mul_one]
  exact v.val j hj

theorem high (v : At O σ ρ) {f : Form65} {n : ℕ}
    (test : check dblBB 9 0 n f=true) : Tiny134 O (ρ^n) (f.eval σ) := by
  have r : Frame O σ dblBB 9 1 ρ := by
    refine ⟨v.nr,one_ne_zero,O.one_mem,v.sr,v.sq,?_⟩
    intro i hi
    rw [one_pow,one_mul,dblBB,Nat.mul_comm,pow_mul,←div_pow]
    exact O.pow_mem (v.val i hi) _
  have u := r.sound test
  rwa [pow_zero,one_mul] at u

theorem physical (v : At O σ ρ) (nv : σ 9≠0) :
    Defects O σ (ρ^9) := by
  have b := plain v nv
  have m0 : σ 0∈O := by simpa only [show wt 0=0 from rfl,pow_zero,div_one] using v.val 0 (by decide)
  have m2 : σ 2∈O := by simpa only [show wt 2=0 from rfl,pow_zero,div_one] using v.val 2 (by decide)
  have m14 : σ 14∈O := by simpa only [show wt 14=0 from rfl,pow_zero,div_one] using v.val 14 (by decide)
  suffices w : Defects O σ (ρ^9*((1:K)^2*1)) by simpa only [one_pow,mul_one] using w
  refine ⟨?_,?_,?_,b.sound testB,b.sound testC,b.sound testF⟩
  · rw [resP,subHW1j_eval,mul_evalHW1j]
    apply b.pull testP
    rw [factorP_val,mul_div_cancel_left₀ _ nv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 8) (O.pow_mem m0 _)) (O.pow_mem m2 _)) (O.pow_mem m14 _)
  · rw [resH,subHW1j_eval,mul_evalHW1j]
    apply b.pull testH
    rw [factorH_val,mul_div_cancel_left₀ _ nv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 24) (O.pow_mem m0 _)) (O.pow_mem m2 _)) (O.pow_mem m14 _)
  · rw [resG,subHW1j_eval,mul_evalHW1j]
    apply b.pull testG
    rw [factorG_val,mul_div_cancel_left₀ _ nv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (natCast_mem O.toSubring 16) (O.pow_mem m0 _)) (O.pow_mem m2 _)) (O.pow_mem m14 _)

theorem corrC (v : At O σ ρ) (nv : σ 9≠0) : Tiny134 O (ρ^9) (errC.eval σ) := by
  rw [errC,subHW1j_eval,mul_evalHW1j,lit_evalHW1j]
  exact (physical v nv).c.sub ((high v highfixC).num 12)

theorem corrF (v : At O σ ρ) (nv : σ 9≠0) : Tiny134 O (ρ^9) (errF.eval σ) := by
  rw [errF,subHW1j_eval,add_evalHW1j,mul_evalHW1j,subHW1j_eval,mul_evalHW1j,mul_evalHW1j,
    lit_evalHW1j,lit_evalHW1j]
  exact ((physical v nv).f.add (((high v highder).sub ((high v highfixC).num 12)).num 4)).sub
    ((high v highfixF).num 4)

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
