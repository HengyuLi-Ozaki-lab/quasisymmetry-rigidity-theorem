import StairW4c
import RatesW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

variable {σ : ℕ → K}

theorem scale_base (c : Base139 O σ) :
    base σ ≠ 0 ∧ Reduces O (base σ) 0 := by
  exact ⟨mul_ne_zero c.nz (pow_ne_zero _ (c.gv.nonzero (neg_ne_zero.mpr one_ne_zero))),
    by simpa only [zero_mul] using c.sz.mul (c.gv.pow 2)⟩

theorem rate_base (c : Base139 O σ) (eq : Rates σ r) :
    ModeW4b O r 1 (base σ) := by
  obtain ⟨ne,se⟩ := scale_base c
  refine ⟨?_,ne⟩
  rw [eq.e,mul_div_cancel_left₀ _ ne,Int.cast_one]
  have p : Reduces O (coreP140.eval σ) 0 := by
    convert (c.gv.mul ((c.gv.mul c.sz).add c.vv)).add (Reduces.one O).neg using 1
    · simp only [coreP140,Form65.eval]
      push_cast
      ring
    · ring
  simpa only [add_zero,sub_zero] using ((Reduces.one O).add se).sub p

theorem shape0 (b : Clock O M r) (c : Base139 O σ) (eq : Rates σ r)
    (mi : ∀ j, σ j ∈ M) (a : GraphZeroW4a O σ) :
    Frame O M r (base σ) 1 := by
  have me : base σ ∈ M := mul_mem (mi _) (pow_mem (mi _) 2)
  obtain ⟨ne,se⟩ := scale_base c
  have oe := as_member se
  have p := edge_small c a
  have q := Band.tiny b oe ne (show coreP140.eval σ ∈ M by
    simp only [coreP140,Form65.eval]
    exact add_mem (mul_mem (mi _) (add_mem (mul_mem (mi _) (mul_mem (mi _) (intCast_mem M _)))
      (mul_mem (mi _) (intCast_mem M _)))) (intCast_mem M _)) p
  have be : Band O M r (base σ) (base σ) := Band.tiny b oe ne me
    (by rw [div_self ne];exact O.one_mem)
  refine ⟨b,me,oe,one_ne_zero,.one,?_,rate_base c eq,?_,by rw [inv_one];exact O.one_mem⟩
  · rw [eq.e,mul_div_cancel_left₀ _ ne,sub_eq_add_neg,← neg_one_mul (coreP140.eval σ)]
    have nm : Band O M r (base σ) (-1) := by
      simpa only [Int.cast_neg,Int.cast_one] using (Band.num (O:=O) (M:=M) (r:=r) (E:=base σ) (-1))
    exact ((Band.one.plus be).plus (nm.mul q)).bound
  · refine ⟨?_,one_ne_zero⟩
    rw [show δ (1:K) = 0 by simpa using derivative_numeral δ 1,mul_zero,zero_div,Int.cast_zero]
    exact Reduces.zero _

theorem shape1 (b : Clock O M r) (c : Base139 O σ) (eq : Rates σ r)
    (mi : ∀ j, σ j ∈ M) (cc : calm σ ∈ O) (a : GraphOneW4a O σ) :
    Frame O M r (base σ) (σ 1)⁻¹ := by
  obtain ⟨ne,se⟩ := scale_base c
  have me : base σ ∈ M := mul_mem (mi _) (pow_mem (mi _) 2)
  have oe := as_member se
  obtain ⟨xx,vv⟩ := other_small b.co c a
  have g := c.gv
  have ng := g.nonzero (neg_ne_zero.mpr one_ne_zero)
  have gi := g.inv (neg_ne_zero.mpr one_ne_zero)
  have og := as_member gi
  have miu := inv_mem (mi 1)
  have um : ModeW4b O r 0 (σ 1)⁻¹ := by
    refine ⟨?_,inv_ne_zero ng⟩
    have t := gi.add (Reduces.one O)
    rw [inv_neg,inv_one,neg_add_cancel] at t
    have small := b.small _ (add_mem miu (one_mem M)) 1
      (by unfold Tiny134;rw [div_one];exact t)
    unfold Tiny134 at small
    rw [map_add,show δ (1:K)=0 by simpa using derivative_numeral δ 1,add_zero,div_one] at small
    rw [Int.cast_zero]
    simpa only [zero_div] using small.div gi (inv_ne_zero (neg_ne_zero.mpr one_ne_zero))
  have ex : sh r 1 ((σ 1)⁻¹+1)/base σ ∈ O := by
    have t := O.add_mem _ _ xx vv
    have k := O.mul_mem _ _ og (O.add_mem _ _ O.one_mem cc)
    convert O.sub_mem t k using 1
    have dr : r*δ (σ 1)⁻¹ = -(r*δ (σ 1))/(σ 1)^2 := by
      rw [Derivation.leibniz_inv,smul_eq_mul,div_eq_mul_inv,←inv_pow]
      ring
    rw [sh,map_add,show δ (1:K)=0 by simpa using derivative_numeral δ 1,add_zero,dr,
      eq.g,Nat.cast_one]
    field_simp [ne,ng]
    ring
  have bu : Band O M r (base σ) (σ 1)⁻¹ := by
    have all : Band O M r (base σ) ((σ 1)⁻¹+1) := .term 1 (add_mem miu (one_mem M))
      (O.add_mem _ _ og O.one_mem) ex
    simpa only [Int.cast_neg,Int.cast_one,add_neg_cancel_right] using all.plus (Band.num (-1))
  have acc : base σ + base σ - σ 1*coreV140.eval σ ∈ M := by
    simp only [coreV140,Form65.eval]
    exact sub_mem (add_mem me me) (mul_mem (mi 1)
      (add_mem (mul_mem (mi _) (mul_mem (mi _) (intCast_mem M _)))
        (add_mem (mul_mem (mi _) (intCast_mem M _)) (intCast_mem M _))))
  have off : (base σ + base σ - σ 1*coreV140.eval σ)/base σ ∈ O := by
    rw [sub_div,add_div,div_self ne,mul_div_assoc]
    exact O.sub_mem (O.add_mem _ _ O.one_mem O.one_mem) (O.mul_mem _ _ (c.mem 1) vv)
  have residual := Band.tiny b oe ne acc off
  refine ⟨b,me,oe,inv_ne_zero ng,bu,?_,rate_base c eq,um,by rw [inv_inv];exact c.mem 1⟩
  have ig : Bound O M r (base σ) (σ 1)⁻¹ (σ 1) := by
    simpa only [inv_inv] using (Bound.inv (O:=O) (M:=M) (r:=r) (E:=base σ) (inv_ne_zero ng))
  rw [eq.e,mul_div_cancel_left₀ _ ne]
  convert (ig.add (((Band.one.plus Band.one).plus residual).bound) bu) using 1
  simp only [coreP140,coreV140,base,Form65.eval]
  push_cast
  ring

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

