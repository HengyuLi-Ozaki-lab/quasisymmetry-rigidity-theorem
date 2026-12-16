import Jets97
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 7100000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}


/-- Both slots of the true position jet, before any reduction. -/
theorem read_vec97 (n : ℕ) :
    read55 h r (vec97 n).1 = δ^[n] (left95 h) ∧
    read55 h r (vec97 n).2 = δ^[n] (right95 h) := by
  induction n with
  | zero =>
    obtain ⟨s,x,w,_⟩ := readS74 h r
    rw [Function.iterate_zero_apply,Function.iterate_zero_apply]
    unfold left95 right95
    rw [← s,← x,← w]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨congrArg δ ih.1,congrArg δ ih.2⟩

theorem split_vec97 (i : ℂ) (n : ℕ) :
    δ^[n] (big95 h i) =
      read55 h r (vec97 n).1 + algebraMap ℂ K i * read55 h r (vec97 n).2 ∧
    δ^[n] (little95 h i) =
      read55 h r (vec97 n).1 - algebraMap ℂ K i * read55 h r (vec97 n).2 := by
  rw [(read_vec97 h r n).1,(read_vec97 h r n).2]
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih.1,ih.2,map_add,map_sub,
      Derivation.leibniz,Derivation.map_algebraMap,mul_zero,add_zero,smul_eq_mul,and_self]

/-- The wedge has the order of the original slots. In the isotropic
product this places the second index on the first positive term. -/
theorem split_pair97 {i : ℂ} (ii : i^2 = -1) (n l : ℕ) :
    2*read55 h r (pair97 false n l) =
      δ^[n] (big95 h i)*δ^[l] (little95 h i) + δ^[l] (big95 h i)*δ^[n] (little95 h i) ∧
    2*algebraMap ℂ K i*read55 h r (pair97 true n l) =
      δ^[l] (big95 h i)*δ^[n] (little95 h i) - δ^[n] (big95 h i)*δ^[l] (little95 h i) := by
  have sq : (algebraMap ℂ K i)^2 = -1 := by rw [← map_pow,ii,map_neg,map_one]
  have dot : read55 h r (pair97 false n l) =
      read55 h r (vec97 n).1 * read55 h r (vec97 l).1 +
      read55 h r (vec97 n).2 * read55 h r (vec97 l).2 := rfl
  have wed : read55 h r (pair97 true n l) =
      read55 h r (vec97 n).1 * read55 h r (vec97 l).2 -
      read55 h r (vec97 n).2 * read55 h r (vec97 l).1 := rfl
  rw [dot,wed,(split_vec97 h r i n).1,(split_vec97 h r i n).2,
    (split_vec97 h r i l).1,(split_vec97 h r i l).2]
  constructor
  · linear_combination 2*read55 h r (vec97 n).2*read55 h r (vec97 l).2*sq
  · ring

theorem pairs97 {co : ConstantsIn O} {v b d : ResidueField O} {η : K} {i : ℂ}
    (chart : Chart95 h r O co v η i b d) (wed : Bool) (n l : ℕ) :
    η^(n+l) * read55 h r (pair97 wed n l) / disc94 h r ∈ O := by
  obtain ⟨ii,_,_,_,_,_,_,_,_,prod,_,_,_,_,_,_,hz,hj,_⟩ := chart
  have pair (m j : ℕ) :
      η^(m+j) * (δ^[m] (big95 h i)*δ^[j] (little95 h i)) / disc94 h r ∈ O := by
    have p := O.mul_mem _ _ (hz m) (hj j)
    rw [div_mul_div_comm,prod] at p
    convert p using 1
    rw [pow_add]
    ring
  have left := pair n l
  have right := pair l n
  rw [Nat.add_comm l n] at right
  have cancel {z : K} (c : ℂ) (nz : c ≠ 0) (mem : algebraMap ℂ K c * z ∈ O) : z ∈ O := by
    have p := O.mul_mem _ _ (co c⁻¹) mem
    rwa [map_inv₀,← mul_assoc,inv_mul_cancel₀ ((map_ne_zero _).mpr nz),one_mul] at p
  obtain ⟨dot,wedge⟩ := split_pair97 h r ii n l
  cases wed with
  | false =>
    apply cancel (2:ℂ) two_ne_zero
    rw [map_ofNat,← mul_div_assoc,mul_left_comm, dot,mul_add,add_div]
    exact O.add_mem _ _ left right
  | true =>
    have ni : i ≠ 0 := by intro e; rw [e] at ii; norm_num at ii
    apply cancel (2*i) (mul_ne_zero two_ne_zero ni)
    rw [map_mul,map_ofNat,← mul_div_assoc,mul_left_comm (2*algebraMap ℂ K i),
      wedge,mul_sub,sub_div]
    exact O.sub_mem right left

end QSR.Integration.Ord.AxisField.Lower

