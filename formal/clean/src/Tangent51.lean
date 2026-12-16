import Short51

/-! A differentiated relation of minimal order, valid in arbitrarily
ramified extensions. No derivation of the residue field is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {O : ValuationSubring K}

def TangentData (O : ValuationSubring K) (t y : K) : Prop :=
  ∃ (A : Subring K) (b : K), (∀ x ∈ A, x ∈ O) ∧
    (∀ x ∈ A, t * δ x ∈ A) ∧ δ t = b ∧ b ∈ A ∧ y ∈ A ∧
    ∃ (n : ℕ) (u w : K) (U : ResidueField O),
      u ∈ A ∧ w ∈ A ∧ Reduces O u U ∧ U ≠ 0 ∧ y^n*u = t*w

theorem tangent_zero [CharZero (ResidueField O)] {t y : K}
    (small : Reduces O t 0) (zero : Reduces O y 0)
    (data : TangentData O t y) : Reduces O (t*δ y) 0 := by
  obtain ⟨A,b,le,stable,rfl,hb,hy,n,u,w,U,hu,hw,ru,nu,eq⟩ := data
  have lift {x : K} (hx : x ∈ A) : ∃ v, Reduces O x v :=
    ⟨_,Reduces.self (⟨_,le x hx⟩ : O)⟩
  obtain ⟨v,hv⟩ := lift (stable y hy)
  by_cases nz : v = 0
  · exact nz ▸ hv
  exfalso
  induction n generalizing u w U with
  | zero =>
    obtain ⟨_,rw'⟩ := lift hw
    simp only [pow_zero,one_mul] at eq
    rw [eq] at ru
    exact nu ((ru.unique (small.mul rw')).trans (zero_mul _))
  | succ n ih =>
    let m := ((n+1:ℕ):K)
    let c := ((n+1:ℕ):ResidueField O)
    have red : Reduces O m c := ⟨(n+1:ℕ),by simp [m],by simp [c]⟩
    have cn : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    obtain ⟨_,du⟩ := lift (stable u hu)
    have rr := (((red.mul hv).mul ru).add (zero.mul du))
    rw [zero_mul,add_zero] at rr
    refine ih (u:=m*(t*δ y)*u+y*(t*δ u)) (w:=δ t*w+t*δ w) (U:=c*v*U)
      (A.add_mem (A.mul_mem (A.mul_mem (natCast_mem A _) (stable y hy)) hu)
        (A.mul_mem hy (stable u hu)))
      (A.add_mem (A.mul_mem hb hw) (stable w hw)) rr
      (mul_ne_zero (mul_ne_zero cn nz) nu) ?_
    have d := congrArg δ eq
    simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
      Nat.succ_sub_one,nsmul_eq_mul] at d
    rw [pow_succ] at d
    unfold m
    linear_combination t*d

theorem no_regular_g (h : Ready u m) {R I P x y z : ResidueField O}
    (base : ∀ a ∈ Coefficients h, a ∈ O) (out : X h ∉ O)
    (small : Reduces O (X h)⁻¹ 0)
    (jet : CurvJet h (1:O) 2 R) (hi : CurvJet h (1:O) 3 I)
    (a : RowP 1 R I) (b : RowDP 1 R I P) (g : RowG 1 R I P x y z) :
    ¬ TangentData O (X h)⁻¹ (polyG (accel h)) := by
  letI : CharZero (ResidueField O) := residue_charZero base
  obtain ⟨zero,bad⟩ := tangent_failure h base out jet hi a b g
  exact fun data => bad (tangent_zero small zero data)

end QSR.Integration.Ord.AxisField.Lower
