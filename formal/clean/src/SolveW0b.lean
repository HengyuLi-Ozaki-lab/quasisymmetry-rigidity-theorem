import ClockW0b
import MatchW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {μ : K} {l k₀ : ResidueField O}

theorem solve0b (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0) (dk : δ (k h)=0)
    (c : Clock0b h O μ l) :
    l = -1 ∧ Reduces O (realInclusion m.a*(μ*j h)) (-1) ∧
    Reduces O (δ (j h)/j h^2) (-putConstant co (m.a:ℂ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have jets := iterate69 (intrinsic_stable h) c.log mj
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have D1 : Reduces O (μ^1*δ^[1] (j h)/j h) 1 := by
    rw [pow_one,Function.iterate_one,c.norm]
    exact Reduces.one O
  have D2 := next0b h c 1 D1
  have D3 := next0b h c 2 D2
  simp only [Nat.cast_one,one_mul,mul_one,Nat.cast_ofNat] at D2 D3
  have mx : μ*j h ∈ O := by
    by_contra out
    obtain ⟨e,one,_,tiny⟩ := pole_inverse out
    have sm : Reduces O (μ*j h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,tiny⟩
    have low (n : ℕ) : (j h)⁻¹^n * δ^[n] (j h)/j h ∈ O ∧
        (n ≠ 0 → Reduces O ((j h)⁻¹^n * δ^[n] (j h)/j h) 0) := by
      have eq : (μ*j h)⁻¹^n * (μ^n * δ^[n] (j h)/j h) = (j h)⁻¹^n * δ^[n] (j h)/j h := by
        rw [mul_inv,mul_pow,mul_comm (μ⁻¹^n),mul_assoc,
          ← mul_div_assoc,← mul_assoc,← mul_pow,inv_mul_cancel₀ c.ne,one_pow,one_mul,mul_div_assoc]
      rw [← eq]
      refine ⟨O.toSubring.mul_mem (as_member (sm.pow n)) (jets n),fun nn => ?_⟩
      simpa only [zero_pow nn,zero_mul] using (sm.pow n).mul (Reduces.self (⟨_,jets n⟩ : O))
    have b : Reduces O ((j h)⁻¹*j h) 1 := by rw [inv_mul_cancel₀ c.nj]; exact Reduces.one O
    have d := (low 1).2 (by decide)
    rw [pow_one,Function.iterate_one] at d
    have p := (match0b h r rows co rk nk dk c.sm c.sm c.nj
      (fun n => (low n).1) b d ((low 2).2 (by decide)) ((low 3).2 (by decide))).1
    simp [polP0b,na] at p
  obtain ⟨b,rb⟩ := (show ∃ b, Reduces O (μ*j h) b from ⟨_,Reduces.self (⟨_,mx⟩ : O)⟩)
  rw [pow_one,Function.iterate_one] at D1
  obtain ⟨p,q⟩ := match0b h r rows co rk nk dk c.tiny c.sm c.nj jets rb D1 D2 D3
  have nb : b ≠ 0 := by
    intro z
    rw [z,mul_zero] at p
    exact match_zero0b c.rate p
  have nl : l= -1 := by
    have ss := c.still _ (mul_mem c.mem mj) mx
    have eq : μ*δ (μ*j h) = (δ μ + 1)*(μ*j h) := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      linear_combination μ*((div_eq_iff c.nj).mp c.norm)
    rw [eq] at ss
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (((c.dμ.add (Reduces.one O)).mul rb).unique ss)).resolve_right nb)
  rw [nl] at p q
  norm_num at p q
  have ab := match_unit0b p q
  have sol := (co.specialize (m.a:ℂ)).mul rb
  rw [ab] at sol
  have inv : δ (j h)/j h^2 = (μ*j h)⁻¹ := by
    apply (eq_inv_of_mul_eq_one_left _)
    rw [div_mul_eq_mul_div,show δ (j h)*(μ*j h)= μ*δ (j h)*j h by ring,
      (div_eq_iff c.nj).mp c.norm,one_mul,← sq,div_self (pow_ne_zero 2 c.nj)]
  have eb : b⁻¹ = -putConstant co (m.a:ℂ) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [neg_mul,ab,neg_neg]
  refine ⟨nl,sol,?_⟩
  rw [inv,← eb]
  exact rb.inv nb

end QSR.Integration.Ord.AxisField.Lower
