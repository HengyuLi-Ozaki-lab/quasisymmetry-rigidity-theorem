import InsideW4j
import CompareW4j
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
variable {R : Subring K} {σ : ℕ → K} {u v w p l B G t₀ : K}

theorem Layer.term (ma : A∈R) (me : E∈R) (z : Next R A E u) :
    Layer R r A E u := by
  apply Layer.next _ z
  obtain ⟨a,ha,b,hb,rfl⟩ := z
  exact R.add_mem (R.mul_mem ma ha) (R.mul_mem me hb)

theorem moving (ma : A∈R) (me : E∈R) (na : A≠0)
    (ha : Drift4d.D r A=E*(-1*A*l)) (ml : l∈R)
    (mv : v/A∈R) (mb : B∈R) (mu : u/A∈R)
    (edge : Layer R r A E (w/A))
    (eq : Drift4d.D r v= -v-A*B*v+w+E*t₀*u) (mt : t₀∈R) :
    Layer R r A E (v/A) := by
  have v1 : Next R A E (A*(-B*(v/A))+E*(t₀*(u/A)+l*(v/A))) :=
    ⟨_,R.mul_mem (R.neg_mem mb) mv,_,R.add_mem (R.mul_mem mt mu) (R.mul_mem ml mv),rfl⟩
  apply Layer.back mv (show (-1:ℤ) ≤ 0 by decide)
  convert edge.add (Layer.term ma me v1) using 1
  change Drift4d.D r (v/A) - ((-1:ℤ):K)*(v/A)=_
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,eq,ha]
  simp only [smul_eq_mul,Int.cast_neg,Int.cast_one,←inv_pow]
  field_simp
  ring

theorem Inside.calm (h : Inside σ R) : Transport4c.calm σ∈R ∧ drift σ∈R := by
  have ha := h.slots 9 (by decide)
  have hd := h.slots 10 (by decide)
  have hw := h.slots 11 (by decide)
  have hai := h.slots 2 (by decide)
  have hb := h.slots 3 (by decide)
  have hi := h.slots 0 (by decide)
  have hg := h.slots 1 (by decide)
  have ht := h.slots 13 (by decide)
  have h₂ : (2:K)∈R := by exact_mod_cast natCast_mem R 2
  have h₄ : (4:K)∈R := by exact_mod_cast natCast_mem R 4
  have h₁ : (-1:K)∈R := R.neg_mem R.one_mem
  have hm : (-2:K)∈R := R.neg_mem h₂
  unfold Transport4c.calm drift
  constructor <;> repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply R.pow_mem | exact R.one_mem

theorem gslow (eq : Rates σ r) (ins : Inside σ (chartRing σ)) (na : σ 9≠0) :
    Next (chartRing σ) (σ 9) (base σ) (Drift4d.D r (σ 1)) := by
  let R := chartRing σ
  have mg : σ 1∈R := root σ 4
  have mx : xi.eval σ/σ 9∈R := root σ 6
  refine ⟨_,R.mul_mem mg (R.sub_mem ins.b mx),_,R.mul_mem mg ins.calm.1,?_⟩
  have h : Drift4d.D r (σ 1) = _ := eq.g
  rw [h]
  norm_num [Transport4c.base,xi,coreB140,Form65.eval]
  field_simp
  ring

theorem invslow (ig : G⁻¹∈R) (d : Next R A E (Drift4d.D r G)) : Next R A E (Drift4d.D r (G⁻¹)) := by
  convert d.mul (R.neg_mem (R.pow_mem ig 2)) using 1
  rw [Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  ring

theorem Layer.steady (ma : A∈R) (me : E∈R) (mx : x∈R)
    (d : Next R A E (Drift4d.D r x)) : Layer R r A E x := by
  apply Layer.back mx (le_refl 0)
  rw [hop,Int.cast_zero,zero_mul,sub_zero]
  exact Layer.term ma me d

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

