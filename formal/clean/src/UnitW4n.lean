import ResidueW4n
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
variable {σ : ℕ → K} {R : Subring K} {α : ℝ} {w : ResidueField O} {i : ℂ}

structure SlowUnit (O : ValuationSubring K) (R : Subring K) (r A E x : K) : Prop where
  slow : Slow R r A E x
  res : ∃ v : ResidueField O, v≠0 ∧ Reduces O x v

theorem SlowUnit.nonzero (s : SlowUnit O R r A E x) : ¬ Reduces O x 0 := by
  obtain ⟨v,hv,p⟩ := s.res
  exact fun k => hv (p.unique k)

theorem SlowUnit.mul (s : SlowUnit O R r A E x) (t : SlowUnit O R r A E y) :
    SlowUnit O R r A E (x*y) := by
  obtain ⟨v,hv,p⟩ := s.res
  obtain ⟨w,hw,q⟩ := t.res
  exact ⟨s.slow.mul t.slow,_,mul_ne_zero hv hw,p.mul q⟩

theorem SlowUnit.pow (s : SlowUnit O R r A E x) (j : ℕ) : SlowUnit O R r A E (x^j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine ⟨⟨R.one_mem,?_⟩,1,one_ne_zero,Reduces.one O⟩
    rw [show r*δ 1 = 0 from (deriv_num r).1];exact Next.zero _ _ _
  | succ j hj =>
    rw [pow_succ]; exact hj.mul s

theorem Table.fixed5 (tab : Table O M r σ R) (co : ConstantsIn O) (z : ℂ) (nz : z≠0) :
    SlowUnit O R r (σ 9) (base σ) (algebraMap ℂ K z) :=
  ⟨Slow.const tab.seeds z,_,(map_ne_zero (putConstant co)).mpr nz,co.specialize z⟩

theorem Table.i5 (tab : Table O M r σ R) (co : ConstantsIn O)
    (hi : σ 0=algebraMap ℂ K i) (sq : i^2= -1) :
    SlowUnit O R r (σ 9) (base σ) (σ 0) := by
  have ni : i≠0 := by intro g;rw [g] at sq;norm_num at sq
  rw [hi]
  exact tab.fixed5 co _ ni

theorem Table.a5 (tab : Table O M r σ R) (sys : Drift4d.System O M r σ)
    (ha : σ 2 = realInclusion α) : SlowUnit O R r (σ 9) (base σ) (σ 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,na,_,_,ra,_⟩ := sys
  refine ⟨?_,_,na,ra⟩
  rw [ha];exact Slow.const tab.seeds (α : ℂ)

theorem Table.w5 (tab : Table O M r σ R) (sys : Drift4d.System O M r σ)
    (hw : Reduces O (σ 11) w) (nw : w≠0) :
    SlowUnit O R r (σ 9) (base σ) (σ 11) :=
  ⟨⟨tab.mw,0,R.zero_mem,_,tab.md,by rw [sys.2.1.w]; ring⟩,w,nw,hw⟩

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

