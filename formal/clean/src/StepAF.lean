import MultAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


variable {x y x₀ y₀ p : K} {A U V₀ W₀ B f s : ResidueField O}

theorem Lin.sub (a : Lin O ρ x x₀ V₀ A) (b : Lin O ρ y y₀ W₀ B) :
    Lin O ρ (x-y) (x₀-y₀) (V₀-W₀) (A-B) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem advance (co : ConstantsIn O) (j : ℕ) (mx : x∈intrinsic h)
    (mr : x₀∈intrinsic h) (dz : δ x₀=0)
    (dr : η*δ x=y-j*p*x) (zero : y₀-j*(2/3)*x₀=0)
    (lp : Lin O ρ p (2/3) (2/3) A)
    (lx : Lin O ρ x x₀ V₀ f) (ly : Lin O ρ y y₀ W₀ B) :
    Pair74 h O η ρ f (B-j*((2/3)*f+V₀*A)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have t := (ly.sub (((num O ρ j).mul lp).mul lx)).step
  rw [zero,sub_zero,← dr,← mul_assoc] at t
  refine ⟨_,sub_mem mx mr,lx.step,?_⟩
  rw [map_sub,dz,sub_zero]
  convert t using 1
  ring

theorem unscale (co : ConstantsIn O) {s₀ : ℂ} (rs : putConstant co s₀=s)
    (ns : s≠0) (q : Pair74 h O η ρ (s*V₀) (s*W₀)) : Pair74 h O η ρ V₀ W₀ := by
  have a := (Pair74.cst (h:=h) (η:=η) co s₀⁻¹).times q
  rwa [map_inv₀,rs,inv_mul_cancel_left₀ ns,inv_mul_cancel_left₀ ns,mul_zero,add_zero] at a

theorem jetstep (j : ℕ) (x : K) (hp : δ η = -p) :
    η*δ (η^j*x) = η^(j+1)*δ x-j*p*(η^j*x) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,hp]
    simp only [pow_succ,Nat.succ_sub_one,Nat.cast_succ,nsmul_eq_mul]
    ring

theorem force (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : δ η= -p) (rp : Reduces O p (2/3))
    (sm : Reduces O (ρ*η) A) :
    Pair74 h O η ρ A (-(2/3)*A) := by
  letI : CharZero (ResidueField O) := co.characteristic
  refine ⟨η,g.inside,sm,?_⟩
  rw [hp,mul_comm]
  exact rp.neg.mul sm

theorem const_nat (u v : ℕ) : δ ((u:K)/v)=0 := by
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz_inv,smul_eq_mul,δ.map_natCast,δ.map_natCast,mul_zero,mul_zero,mul_zero,
    add_zero]

end QSR.Integration.Ord.AxisField.Lower.CrossAF
