import GaugeW4j
import SeedsW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K}
theorem triple {t x z p U V T H g : K} {R : Subring K}
    (field : Drift4d.Field r t x z p U V T H)
    (eq : Drift4d.D r A = E*(-1*A*b)) (na : A≠0) (ma : A∈R) (me : E∈R)
    (mb : b∈R) (ig : g⁻¹∈R) (ng : g≠0) (et : E=t*g^2)
    (mx : x/A∈R) (mz : z/A∈R) (mp : p/A∈R)
    (sp : U/A∈R ∧ V/A∈R ∧ T/A∈R) :
    Layer R r A E (x/A) ∧ Layer R r A E (z/A) ∧ Layer R r A E (p/A) := by
  have z₀ : Layer R r A E ((0:K)/A) := by
    rw [zero_div];exact Layer.term ma me (Next.zero _ _ _)
  have l : E * (g⁻¹)^2 = t := by rw [et];field_simp
  have m := R.pow_mem ig 2
  have xx : Layer R r A E (x/A) := by
    apply moving ma me na eq mb mx (R.add_mem (R.add_mem mp mp) mz) sp.1 z₀ _ m
    rw [field.dx,l]
    field_simp
    ring
  have nx : Layer R r A E (-x/A) := by rw [neg_div];exact xx.neg
  refine ⟨xx,?_,?_⟩
  · apply moving ma me na eq mb mz (R.add_mem mp mz) sp.2.1 nx _ m
    rw [field.dz,l]
    field_simp
    ring
  · apply moving ma me na eq mb mp (R.add_mem (R.add_mem mp mz) mx) sp.2.2 z₀ _ m
    rw [field.dp,l]
    field_simp
    ring

theorem layers (c : Base139 O σ) (b : Inside σ (chartRing σ))
    (sys : Drift4d.System O M r σ) :
    ∀ j, Layer (chartRing σ) r (σ 9) (base σ) (roots σ j) := by
  let R := chartRing σ
  have eq := sys.2.1
  have ma : σ 9∈R := root σ 0
  have me : base σ∈R := root σ 1
  have my : σ 10∈R := root σ 2
  have mg : σ 1∈R := root σ 4
  have ig : (σ 1)⁻¹∈R := root σ 5
  have mw : σ 11∈R := root σ 3
  have mx : xi.eval σ/σ 9∈R := root σ 6
  have mz : zc.eval σ/σ 9∈R := root σ 7
  have mp : pc.eval σ/σ 9∈R := root σ 8
  have ng := c.gv.nonzero (neg_ne_zero.mpr one_ne_zero)
  have mCalm : calm σ∈R := b.calm.1
  have mxp := triple sys.1 (show Drift4d.D r (σ 9) = base σ*(-1*σ 9*calm σ) from eq.a)
    c.ng ma me mCalm ig ng rfl mx mz mp (b.speeds c.sq c.ng)
  have gd := gslow eq b c.ng
  intro j
  fin_cases j
  · exact Layer.term ma me ⟨1,R.one_mem,0,R.zero_mem,by change σ 9=_;ring⟩
  · exact Layer.term ma me ⟨0,R.zero_mem,1,R.one_mem,by change base σ=_;ring⟩
  · apply Layer.entry my (show (-1:ℤ) ≤ 0 by decide) _ ma me
    refine ⟨0,R.zero_mem,_,R.mul_mem my mCalm,?_⟩
    rw [hop,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,eq.d];ring
  · exact Layer.steady ma me mw ⟨0,R.zero_mem,_,b.calm.2,by
      change r*δ (σ 11)=_;rw [eq.w];ring⟩
  · exact Layer.steady ma me mg gd
  · exact Layer.steady ma me ig (invslow ig gd)
  · exact mxp.1
  · exact mxp.2.1
  · exact mxp.2.2

theorem measuredTable (c : Base139 O σ) (fr : FixedSlots σ) (mi : ∀ j, σ j∈M)
    (lim : Limits140 O σ) (sys : Drift4d.System O M r σ) :
    Table O M r σ (chartRing σ) := by
  have ng := c.gv.nonzero (neg_ne_zero.mpr one_ne_zero)
  have b := inside fr c.ng ng
  refine ⟨⟨9,roots σ,rfl,?_⟩,root σ 0,root σ 1,root σ 2,root σ 3,b.calm.1,b.calm.2,root σ 8⟩
  intro j
  have md : ∀ f : Form65, f.eval σ ∈ M := fun f => Face4h.formMem mi f
  obtain ⟨mx,mz,mp,_⟩ := Drift4d.shifted c lim
  refine ⟨?_,?_,layers c b sys j⟩
  · fin_cases j
    · exact mi 9
    · exact mul_mem (mi 13) (pow_mem (mi 1) 2)
    · exact mi 10
    · exact mi 11
    · exact mi 1
    · exact inv_mem (mi 1)
    · exact div_mem (md xi) (mi 9)
    · exact div_mem (md zc) (mi 9)
    · exact div_mem (md pc) (mi 9)
  · fin_cases j
    · exact c.mem 9
    · exact as_member (scale_base c).2
    · exact c.mem 10
    · exact c.mem 11
    · exact c.mem 1
    · exact as_member (c.gv.inv (neg_ne_zero.mpr one_ne_zero))
    · exact mx
    · exact mz
    · exact mp

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

