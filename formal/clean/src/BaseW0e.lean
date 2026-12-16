import AssemblyW0d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

section
variable {O : ValuationSubring K} {W x y : K} {X Y : ResidueField O} {n m : ℕ}

def Level0e (O : ValuationSubring K) (W : K) (n : ℕ) (x : K) (X : ResidueField O) : Prop :=
  Reduces O (x/W^n) X

theorem Level0e.add (a : Level0e O W n x X) (b : Level0e O W n y Y) :
    Level0e O W n (x+y) (X+Y) := by
  unfold Level0e at *
  rw [add_div]
  exact a.add b

theorem Level0e.mul (a : Level0e O W n x X) (b : Level0e O W m y Y) :
    Level0e O W (n+m) (x*y) (X*Y) := by
  unfold Level0e at *
  rw [pow_add,← div_mul_div_comm]
  exact a.mul b

theorem Level0e.pow (a : Level0e O W n x X) (m : ℕ) :
    Level0e O W (n*m) (x^m) (X^m) := by
  unfold Level0e at *
  rw [pow_mul,← div_pow]
  exact a.pow m

theorem Level0e.raise (a : Level0e O W n x X) (sw : Reduces O W⁻¹ 0)
    (m : ℕ) (lt : n < m) : Level0e O W m x 0 := by
  unfold Level0e at *
  have v := a.mul (sw.pow (m-n))
  rw [inv_pow,← div_eq_mul_inv,← div_mul_eq_div_div,← pow_add,Nat.add_sub_of_le lt.le,
    zero_pow (Nat.sub_ne_zero_of_lt lt),mul_zero] at v
  exact v

theorem base0e (W : K) (a : Reduces O x X) : Level0e O W 0 x X := by
  unfold Level0e
  rwa [pow_zero,div_one]

theorem head0e (O : ValuationSubring K) (nw : W ≠ 0) : Level0e O W 1 W 1 := by
  unfold Level0e
  rw [pow_one,div_self nw]
  exact Reduces.one O

end
noncomputable def clean0e : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun n => n=0 ∨ (2 ≤ n ∧ n ≤ 16))
    (fun _ => true) (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ a => a)

section
variable {O : ValuationSubring K}
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem clean_mem0e (co : ConstantsIn O) (mk : k h ∈ O)
    (t : Term55) (c : clean0e t = true) : read55 h r t ∈ O := by
  induction t with
  | atom n =>
    change decide (n=0 ∨ (2 ≤ n ∧ n ≤ 16)) = true at c
    rcases of_decide_eq_true c with rfl | ⟨lo,hi⟩
    · exact mk
    interval_cases n <;> exact co _
  | lit n => exact natCast_mem O.toSubring n
  | add _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    exact O.toSubring.add_mem (a u) (b v)
  | mul _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    exact O.toSubring.mul_mem (a u) (b v)
  | neg _ a => exact neg_mem (a c)
  | pow _ n a => exact O.pow_mem (a c) n
  | _ => exact False.elim (Bool.false_ne_true c)

theorem tiny_coef0e (co : ConstantsIn O) (mk : k h ∈ O)
    (t : Term55) (c : clean0e t = true) :
    ∃ X, Level0e O (W h) 0 (read55 h r t) X :=
  ⟨_,base0e _ (Reduces.self (⟨_,clean_mem0e h r co mk t c⟩ : O))⟩
variable {μ x : K} {X : ResidueField O} {n : ℕ}

theorem next0e (c : Clock0b h O μ (-1)) (mw : Reduces O (μ*W h) (-1))
    (mx : x ∈ intrinsic h) (p : Level0e O (W h) n x X) :
    Level0e O (W h) (n+1) (δ x) (-(n:ResidueField O)*X) := by
  unfold Level0e at *
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have ml : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mW : W h ∈ intrinsic h := ml (first_coords h).2.1
  have dn : μ*δ (W h)/W h=1 := by
    rw [shear h,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,
      smul_zero,add_zero,mul_left_comm,mul_div_mul_left _ _ ((map_ne_zero _).mpr
        (Complex.ofReal_ne_zero.mpr m.a_ne)),c.norm]
  have d := c.still _ (div_mem mx (pow_mem mW n)) (as_member p)
  have rn : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have q := (d.add (rn.mul p)).div mw (neg_ne_zero.mpr one_ne_zero)
  rw [zero_add,div_neg,div_one,← neg_mul] at q
  convert q using 1
  rw [deriv_div δ _ _ (pow_ne_zero n nw),Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  rw [show (n:K)* (x/W h^n) = (μ*δ (W h)/W h)*n*(x/W h^n) by rw [dn,one_mul]]
  cases n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    field_simp [nw,c.ne]
    ring
  | succ n =>
    rw [Nat.succ_sub_one]
    field_simp [nw,c.ne]
    ring

theorem defs0e :
    read55 h r w0d = W h ∧ read55 h r u0d = U h := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hw : read55 h r w0d = W h := (shear h).symm
  refine ⟨hw,?_⟩
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let lam := algebraMap ℂ K (m.lam:ℂ)
  change (a*lam/k h^2-a^2/k h^4 - (δ (read55 h r w0d) + a*b+(read55 h r w0d)^2))/((2:ℕ):K) = U h
  rw [hw,Nat.cast_ofNat]
  apply (div_eq_iff two_ne_zero).mpr
  rw [shear_law h]
  ring
end
end QSR.Integration.Ord.AxisField.Lower
