import TableW4l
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
variable {σ : ℕ → K} {R : Subring K}

theorem Next.mem (h : Next R A E x) (ma : A∈R) (me : E∈R) : x∈R := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact R.add_mem (R.mul_mem ma hu) (R.mul_mem me hv)

theorem closeD {f : Fin 9 → K} 
    (h : ∀ i, Drift4d.D r (f i) ∈ Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K))) :
    ∀ x ∈ Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K)),
      Drift4d.D r x ∈ Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K)) := by
  let S := Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K))
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x h₀ =>
    rcases h₀ with ⟨i,rfl⟩|⟨z,rfl⟩
    · exact h i
    · rw [Derivation.map_algebraMap];exact S.zero_mem
  | zero => rw [map_zero];exact S.zero_mem
  | one => rw [(deriv_num r).1];exact S.zero_mem
  | add x y _ _ i j => rw [map_add];exact S.add_mem i j
  | neg x _ i => rw [map_neg];exact S.neg_mem i
  | mul x y hx hy i j =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact S.add_mem (S.mul_mem hx j) (S.mul_mem hy i)

theorem scaledClosed (c : Base139 O σ) (fr : FixedSlots σ) (mi : ∀ j, σ j∈M)
    (lim : Limits140 O σ) (sys : Drift4d.System O M r σ) :
    ∀ x∈scaledRing σ, r * δ x∈scaledRing σ := by
  let S := scaledRing σ
  have tab := scaledTable c fr mi lim sys
  have eq := sys.2.1
  have ng := c.gv.nonzero (neg_ne_zero.mpr one_ne_zero)
  have gd := (gslow eq (inside fr c.ng ng) c.ng).mono (incR (unitD sys).1)
  have pg : coreP140.eval σ∈S := by
    have h := S.mul_mem tab.ma tab.mp
    rwa [mul_div_cancel₀ _ c.ng] at h
  obtain ⟨dx,dz,dp⟩ := scaledNext c fr sys
  have mx : xi.eval σ/(σ 9*σ 10)∈S := gen σ 6
  have mz : Drift4d.D r (zc.eval σ/(σ 9*σ 10))∈S := by
    have h := S.sub_mem (dz.mem tab.ma tab.me) mx
    rwa [add_sub_cancel_right] at h
  have all : ∀ i, Drift4d.D r (scaledRoots σ i) ∈ S := by
    intro i
    fin_cases i
    · change r * δ (σ 9) ∈ S
      rw [eq.a]
      exact S.mul_mem tab.me (S.mul_mem (S.mul_mem (S.neg_mem S.one_mem) tab.ma) tab.mc)
    · change r * δ (base σ) ∈ S
      rw [eq.e]
      exact S.mul_mem tab.me (S.sub_mem (S.add_mem S.one_mem tab.me) pg)
    · change r * δ (σ 10) ∈ S
      rw [eq_sub_of_add_eq eq.d]
      exact S.sub_mem (S.mul_mem tab.me (S.mul_mem tab.my tab.mc)) tab.my
    · change r * δ (σ 11) ∈ S
      rw [eq.w];exact S.mul_mem tab.me tab.md
    · exact gd.mem tab.ma tab.me
    · exact (invslow (show (σ 1)⁻¹∈S from gen σ 5) gd).mem tab.ma tab.me
    · exact dx.mem tab.ma tab.me
    · exact mz
    · exact dp.mem tab.ma tab.me
  exact closeD (f:=scaledRoots σ) all

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

