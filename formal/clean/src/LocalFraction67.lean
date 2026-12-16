import Assembly64

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
open scoped nonZeroDivisors
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-- A two-generator fractional ideal over a Dedekind domain is invertible.
Writing 1 in (1,x) (1,x)⁻¹ gives a denominator which stays a unit at
any valuation ring containing x. This includes the zero-center case. -/
theorem local_fraction67 (A : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A]
    {W F : Type} [Field W] [Field F] [Algebra A W] [IsFractionRing A W]
    {O : ValuationSubring F} (φ : W →+* F)
    (inside : ∀ z : A, φ (algebraMap A W z) ∈ O) (x : W) (hx : φ x ∈ O) :
    ∃ a b : A, φ (algebraMap A W b) ≠ 0 ∧ (φ (algebraMap A W b))⁻¹ ∈ O ∧
      φ x = φ (algebraMap A W a) / φ (algebraMap A W b) := by
  let I : FractionalIdeal A⁰ W := 1 + FractionalIdeal.spanSingleton A⁰ x
  have h1 : (1:W) ∈ I := by
    exact (FractionalIdeal.mem_add _ _ _).mpr
      ⟨1,FractionalIdeal.one_mem_one _,0,(FractionalIdeal.mem_spanSingleton _).mpr ⟨0,zero_smul _ _⟩,add_zero _⟩
  have h2 : x ∈ I := by
    exact (FractionalIdeal.mem_add _ _ _).mpr
      ⟨0,(FractionalIdeal.mem_one_iff _).mpr ⟨0,map_zero _⟩,x,FractionalIdeal.mem_spanSingleton_self _ _,zero_add _⟩
  have nonzero : I ≠ 0 := fun e => one_ne_zero ((FractionalIdeal.eq_zero_iff.mp e) _ h1)
  have unit : I * I⁻¹ = 1 := FractionalIdeal.mul_inv_cancel nonzero
  have total : (1:W) ∈ I⁻¹ + FractionalIdeal.spanSingleton A⁰ x * I⁻¹ := by
    rw [show I⁻¹ + FractionalIdeal.spanSingleton A⁰ x * I⁻¹ = (1 + FractionalIdeal.spanSingleton A⁰ x) * I⁻¹ by rw [add_mul,one_mul]]
    rw [show (1 + FractionalIdeal.spanSingleton A⁰ x) = I from rfl,unit]
    exact FractionalIdeal.one_mem_one _
  obtain ⟨u,hu,v,hv,uv⟩ := (FractionalIdeal.mem_add _ _ _).mp total
  obtain ⟨z,hz,rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hv
  have pair (b : W) (hb : b ∈ I⁻¹) :
      (∃ a : A, algebraMap A W a = b) ∧ (∃ a : A, algebraMap A W a = x * b) := by
    have a := FractionalIdeal.mul_mem_mul h1 hb
    have w := FractionalIdeal.mul_mem_mul h2 hb
    rw [unit,one_mul] at a
    rw [unit] at w
    exact ⟨(FractionalIdeal.mem_one_iff _).mp a,(FractionalIdeal.mem_one_iff _).mp w⟩
  have inO (b : W) (hb : b ∈ I⁻¹) : φ b ∈ O := by
    obtain ⟨t,rfl⟩ := (pair b hb).1
    exact inside t
  let U : O := ⟨φ u,inO u hu⟩
  let Z : O := ⟨φ z,inO z hz⟩
  let X : O := ⟨φ x,hx⟩
  have unity : U + X*Z = 1 := by
    apply Subtype.ext
    change φ u + φ x * φ z = 1
    rw [← map_mul,← map_add,uv,map_one]
  have wit : ∃ b ∈ I⁻¹, φ b ≠ 0 ∧ (φ b)⁻¹ ∈ O := by
    have choose : residue O U ≠ 0 ∨ residue O Z ≠ 0 := by
      by_cases h : residue O U = 0
      · right
        intro hz'
        have eq := congrArg (residue O) unity
        rw [map_add,map_mul,h,hz',mul_zero,zero_add,map_one] at eq
        exact zero_ne_one eq
      · exact .inl h
    have den (b : O) (hb : residue O b ≠ 0) : (b:F) ≠ 0 ∧ (b:F)⁻¹ ∈ O := by
      exact ⟨(Reduces.self b).nonzero hb, Fast.as_member ((Reduces.self b).inv hb)⟩
    rcases choose with a|b
    · exact ⟨u,hu,den U a⟩
    · exact ⟨z,hz,den Z b⟩
  obtain ⟨b,hb,nb,ib⟩ := wit
  obtain ⟨⟨d,hd⟩,a,ha⟩ := pair b hb
  refine ⟨a,d,hd.symm ▸ nb,hd.symm ▸ ib,?_⟩
  rw [ha,hd,map_mul,mul_div_cancel_right₀ _ nb]

end QSR.Integration.Ord.AxisField.Lower
