import EndSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

open Polynomial
variable {x y : K}

theorem reflect (co : ConstantsIn O) (rx : Reduces O x 0) (hx : conjugateK x=x)
    (p : ℂ[X]) :
    Reduces O (conjugateK (aeval x p)) (putConstant co (starRingEnd ℂ (p.eval 0))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval_C,conjugateK_constant]
    exact co.specialize _
  | add a b ha hb =>
    rw [map_add,map_add,eval_add,map_add,map_add]
    exact ha.add hb
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul (aeval x) _ Polynomial.X,aeval_X,map_mul conjugateK,hx,eval_mul,eval_X,mul_zero,map_zero,map_zero]
    simpa only [mul_zero] using ih.mul rx

theorem outside (tx : Transcendental ℂ x)
    (hx : conjugateK x=x) (hy : conjugateK y=y)
    (reg : ∀ O : ValuationSubring K, ConstantsIn O → x∈O → y∈O)
    (nonreal : ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, Reduces O x 0 →
      ∀ b : ℝ, ¬ Reduces O y (putConstant co (b:ℂ))) :
    y∉IntermediateField.adjoin ℂ {x} := by
  intro mem
  obtain ⟨_,O,co,s⟩ := finite_fibre tx 0
  rw [map_zero,sub_zero] at s
  have ny : y≠0 := by
    intro z
    apply nonreal O co s 0
    rw [z,Complex.ofReal_zero,map_zero]
    exact Reduces.zero O
  have mild : Mild x y := by
    intro c P cp sm
    have i := sum (as_member sm) (cp c)
    rw [sub_add_cancel] at i
    exact smulW1f sm (reg P cp i)
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ _).mp mem
  have nz : aeval x q ≠ 0 := fun e => ny (by rw [eq,e,div_zero])
  have nq : q ≠ 0 := fun e => nz (by rw [e,map_zero])
  obtain ⟨r,hr⟩ := remove_den tx mild p q nq (by rw [eq,mul_div_cancel₀ _ nz])
  have rx : Reduces O x (putConstant co 0) := by rwa [map_zero]
  have v := polynomial co rx r
  have u := reflect co s hx r
  rw [←hr,hy] at u
  rw [←hr] at v
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp ((putConstant co).injective (u.unique v))
  rw [ha] at v
  exact nonreal O co s a v

open IntermediateField

theorem twist (F : IntermediateField ℂ K) (ny : y∉F) (sq : y^2∈F) :
    ∃ f : (IntermediateField.adjoin F {y}) →ₐ[F] K,
      f (AdjoinSimple.gen F y)= -y := by
  let c : F := ⟨_,sq⟩
  have p : Monic ((Polynomial.X:F[X])^2-C c) :=
    monic_X_pow_sub_C c (by decide)
  have hit : aeval y ((Polynomial.X:F[X])^2-C c)=0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hy : IsIntegral F y := ⟨_,p,hit⟩
  have two : 2 ≤ (minpoly F y).natDegree := by
    rw [minpoly.two_le_natDegree_iff hy]
    rintro ⟨a,ha⟩
    exact ny (ha ▸ a.property)
  have g := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hy) p
    (minpoly.dvd F y hit) (by rwa [natDegree_X_pow_sub_C])
  have root : -y ∈ (minpoly F y).aroots K := by
    rw [mem_aroots]
    refine ⟨(minpoly.monic hy).ne_zero,?_⟩
    rw [←g,map_sub,map_pow,aeval_X,aeval_C,neg_sq]
    exact sub_self _
  exact ⟨_,algHomAdjoinIntegralEquiv_symm_apply_gen F hy ⟨-y,root⟩⟩

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
