import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {E L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}

theorem strictSlopeW1i (le : L ≤ M) (alg : ∀ x ∈ M, IsAlgebraic L x)
    (inc : ∀ x ∈ E, x ∈ O) (tn : t ≠ 0)
    (small : Reduces O t 0) (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (de : ∀ x ∈ E, Reduces O (μ * D x) 0) (all : ∀ x ∈ M, μ * D x / x ∈ O)
    (zero : ∀ x ∈ M, x ∈ O → Reduces O (μ * D x) 0)
    (dt : Reduces O (μ * D t / t) (-1)) {x : F}
    (hx : x ∈ M) (nx : x ≠ 0) (ix : Reduces O x 0)
    {w : ResidueField O} (rx : Reduces O (μ * D x / x) w) :
    ∃ n m : ℕ, n ≠ 0 ∧ m ≠ 0 ∧ (n:ResidueField O) * w = -m := by
  obtain ⟨n,hn,a,ha,na,u,v⟩ := algebraic_tie67 O nx (alg x hx)
  have z := (zero _ (mul_mem (le ha) (pow_mem hx n)) u).mul (Reduces.self (⟨_,v⟩ : O))
  rw [zero_mul] at z
  have ai : a⁻¹ ∈ O := by
    have r := O.toSubring.mul_mem v (O.pow_mem (as_member ix) n)
    rwa [mul_inv, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nx),mul_one] at r
  obtain ⟨m,p,_,s,ns,hp,dp,fac⟩ := factor_rat75 le inc tn small eq de all
    (inv_mem ha) (inv_ne_zero na) ai
  have nm : m ≠ 0 := by
    rintro rfl
    rw [pow_zero,one_mul] at fac
    have smallx := (Reduces.self (⟨_,v⟩:O)).mul (ix.pow n)
    rw [zero_pow hn,mul_zero] at smallx
    change Reduces O ((a*x^n)⁻¹*x^n) 0 at smallx
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ (pow_ne_zero n nx),mul_one,fac] at smallx
    exact ns (hp.unique smallx)
  have np : p ≠ 0 := by
    rintro rfl
    exact ns (hp.unique (Reduces.zero O))
  have zeroP := dp.mul (hp.inv ns)
  rw [zero_mul,← div_eq_mul_inv] at zeroP
  have rn (i : ℕ) : Reduces O (i:F) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
  have ra : Reduces O (μ*D a⁻¹/a⁻¹) (-(m:ResidueField O)) := by
    rw [fac,mul_comm (t^m)]
    by_cases m0 : m=0
    · simpa only [m0,pow_zero,mul_one,Nat.cast_zero,neg_zero] using zeroP
    have r := ((rn m).mul dt).add zeroP
    rw [← log_monomial67 D μ m0 np tn,sub_add_cancel,mul_neg_one,add_zero] at r
    exact r
  have aeq : μ*D a⁻¹/a⁻¹ = -(μ*D a/a) := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  rw [aeq] at ra
  have b := z.add ra
  rw [← div_eq_mul_inv,← sub_eq_add_neg,log_monomial67 D μ hn na nx,zero_add] at b
  exact ⟨n,m,hn,nm,((rn n).mul rx).unique b⟩


end QSR.Integration.Ord.AxisField.Lower
