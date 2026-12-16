import FinalW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {μ t x : K}
variable {l : ResidueField O}

theorem speeds0g (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (clock : Clock0b h O μ (-1)) (rt : Reduces O (μ/t) (-1))
    (nt : t ≠ 0) (mt : t ∈ intrinsic h) (mx : x ∈ intrinsic h)
    (dt : Reduces O (δ t) 1) (sx : Reduces O x 0)
    (out : x/t^2 ∉ O) (rate : Reduces O (μ*δ x/x) (-l)) :
    (2*l-7)*(l^2-5*l-4) ≠ 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nx : x ≠ 0 := fun e => out (by rw [e,zero_div]; exact O.zero_mem)
  have lo : Positive0c l := by
    have bad : x⁻¹ ∉ O := by
      intro mem
      have p := sx.mul (Reduces.self (⟨_,mem⟩ : O))
      change Reduces O (x*x⁻¹) (0*_) at p
      rw [zero_mul,mul_inv_cancel₀ nx] at p
      exact zero_ne_one (p.unique (Reduces.one O))
    apply positive0c h l2 f rank co pole clock (inv_mem mx) bad
    have p := rate.neg
    rw [neg_neg] at p
    convert p using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp [nx]; ring
  have hi : Positive0c (2-l) := by
    apply positive0c h l2 f rank co pole clock (div_mem mx (pow_mem mt 2)) out
    have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
    have p := rate.sub ((two.mul rt).mul dt)
    convert p using 1
    · rw [deriv_div δ _ _ (pow_ne_zero _ nt),Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
        Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
      field_simp [nx,nt]
      ring
    · ring
  obtain ⟨n,m,nn,nm,eq⟩ := lo
  obtain ⟨a,b,na,nb,eq'⟩ := hi
  intro bad
  rcases mul_eq_zero.mp bad with z|z
  · apply (show ((2*b+3*a:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
    push_cast
    linear_combination -2*eq' - (a:ResidueField O)*z
  apply (show ((m*b+3*m*a+4*n*a:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr
    (by have p : 0 < m*b := Nat.mul_pos (Nat.pos_of_ne_zero nm) (Nat.pos_of_ne_zero nb);omega))
  push_cast
  linear_combination -(m:ResidueField O)*eq' -
    (a:ResidueField O)*(5-l)*eq - (n:ResidueField O)*(a:ResidueField O)*z

end QSR.Integration.Ord.AxisField.Lower
