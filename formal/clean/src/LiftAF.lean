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


theorem lift {s : ResidueField O} (a : ℂ) (sq : 117*s^2+580*(putConstant co a)^2=0) :
    ∃ s₀ : ℂ, 117*(algebraMap ℂ K s₀)^2 + 580*(algebraMap ℂ K a)^2 = 0 ∧ putConstant co s₀=s := by
  letI : CharZero (ResidueField O) := co.characteristic
  let b := Complex.I * (Real.sqrt (580/117) : ℂ) * a
  have br : ((Real.sqrt (580/117) : ℝ):ℂ)^2 = 580/117 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  have z : 117*b^2 + 580*a^2 = 0 := by
    unfold b
    rw [mul_pow,mul_pow,Complex.I_sq,br]
    ring
  have z1 := congrArg (algebraMap ℂ K) z
  have z2 := congrArg (putConstant co) z
  simp only [map_add,map_mul,map_pow,map_ofNat,map_zero] at z1 z2
  have eq : (putConstant co b)^2=s^2 := by linear_combination (1/117)*z2 - (1/117)*sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact ⟨b,z1,e⟩
  · exact ⟨-b,by rw [map_neg,neg_sq];exact z1,by rw [map_neg,e,neg_neg]⟩

theorem measured {s₀ : ℂ} {s : ResidueField O} (co : ConstantsIn O)
    (rs : putConstant co s₀=s) (j : Jet2g h O η s₀ (2/3) (8/9) (16/9)) :
    Reduces O (η*y2g h) s ∧ Reduces O (η^2*δ (y2g h)) (2*s/3) ∧
    Reduces O (η^3*δ (δ (y2g h))) (8*s/9) ∧ Reduces O (η^4*δ (δ (δ (y2g h)))) (16*s/9) := by
  have hs := co.specialize s₀
  rw [rs] at hs
  have z0 := j.z0
  have z1 := j.z1
  have z2 := j.z2
  have z3 := j.z3
  unfold z2g at z0 z1 z2 z3
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap,mul_zero,add_zero]
    at z1 z2 z3
  refine ⟨?_,?_,?_,?_⟩
  · convert z0.add (hs.mul j.u0) using 1 <;> ring
  · convert z1.add (hs.mul j.u1) using 1 <;> ring
  · convert z2.add (hs.mul j.u2) using 1 <;> ring
  · convert z3.add (hs.mul j.u3) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.CrossAF
