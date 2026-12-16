import TransferW1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem no_poleW1 (rows : FieldRows h r) (dk : δ (k h)=0) {O : ValuationSubring K}
    (inc : ∀ x ∈ Positions h, x ∈ O) : δ (j h) ∈ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_contra bad
  obtain ⟨ε,one,_,zero⟩ := pole_inverse bad
  have se : Reduces O (ε:K) 0 := ⟨ε,rfl,zero⟩
  have co : ConstantsIn O := fun x => inc _ ((Positions h).algebraMap_mem x)
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have uk : (⟨k h,mk⟩ : Positions h) ≠ 0 := by
    intro c
    exact nk (congrArg Subtype.val c)
  obtain ⟨κ,nκ,rk⟩ := base_unit67 inc _ uk
  change Reduces O (k h) κ at rk
  have rj := Reduces.self (⟨_,inc _ mj⟩ : O)
  have cond := transferW1 h r rows dk co rk nκ rj se one
  have r121 : Reduces O 121 121 := by simpa only [map_ofNat] using co.specialize (121:ℂ)
  have r81 : Reduces O 81 81 := by simpa only [map_ofNat] using co.specialize (81:ℂ)
  have small := (((r121.mul (rk.pow 4)).mul (rj.pow 2)).add r81)
  rw [cond] at small
  have eq : 121*k h^4*j h^2+81=0 := by
    by_contra nz
    have mem : 121*k h^4*j h^2+81 ∈ Positions h :=
      add_mem (mul_mem (mul_mem (natCast_mem _ 121) (pow_mem mk 4)) (pow_mem mj 2))
        (natCast_mem _ 81)
    obtain ⟨w,nw,pw⟩ := base_unit67 inc ⟨_,mem⟩ (fun q => nz (congrArg Subtype.val q))
    exact nw (pw.unique small)
  have nj : j h ≠ 0 := by
    intro e
    rw [e] at eq
    norm_num at eq
  have rate := congrArg δ eq
  rw [map_add,derivative_numeral δ 81,map_zero] at rate
  simp only [Derivation.leibniz,Derivation.leibniz_pow,derivative_numeral δ 121,dk,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,mul_zero,add_zero] at rate
  have force : 242*k h^4*j h*δ (j h)=0 := by linear_combination rate
  have z := (mul_eq_zero.mp force).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk)) nj)
  apply bad
  rw [z]
  exact O.zero_mem

open Polynomial in
theorem no_constantW1 (rows : FieldRows h r) (alg : IsAlgebraic ℂ (k h))
    (fast : FastTwo h (W h) (U h)) : False := by
  have dk : δ (k h)=0 := by
    have hi := alg.isIntegral
    have hq : (minpoly ℂ (k h)).leadingCoeff = 1 := minpoly.monic hi
    have hd : (minpoly ℂ (k h)).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
    have a : aeval (k h) (minpoly ℂ (k h)) = 0 := minpoly.aeval ℂ (k h)
    rw [eq_X_add_C_of_degree_eq_one hd,hq,C_1,one_mul,aeval_add,aeval_X,aeval_C,
      add_eq_zero_iff_eq_neg] at a
    rw [a,map_neg,Derivation.map_algebraMap,neg_zero]
  obtain ⟨_,_,⟨O,inc,out,_⟩,_⟩ := fast
  have dj := no_poleW1 h r rows dk inc
  obtain ⟨mk,mw⟩ := positions_mem h
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let l := algebraMap ℂ K (m.lam:ℂ)
  have ma : a ∈ Positions h := (Positions h).algebraMap_mem _
  have mb : b ∈ Positions h := (Positions h).algebraMap_mem _
  have ml : l ∈ Positions h := (Positions h).algebraMap_mem _
  have mz : a*l/k h^2-a^2/k h^4-a*b-W h^2 ∈ Positions h :=
    sub_mem (sub_mem (sub_mem (div_mem (mul_mem ma ml) (pow_mem mk 2))
      (div_mem (pow_mem ma 2) (pow_mem mk 4))) (mul_mem ma mb)) (pow_mem mw 2)
  have dw : δ (W h) = a*δ (j h) := by
    rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  have z : U h = (a*l/k h^2-a^2/k h^4-a*b-W h^2-a*δ (j h))*(2:K)⁻¹ := by
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    rw [← dw,← div_eq_mul_inv,eq_div_iff two_ne_zero]
    unfold a b l
    linear_combination shear_law h
  apply out
  rw [z]
  exact O.toSubring.mul_mem (O.sub_mem (inc _ mz) (O.toSubring.mul_mem (inc _ ma) dj))
    (inc _ (inv_mem (show (2:K) ∈ Positions h from natCast_mem _ 2)))

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem projectionW1 {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (r : Remaining) (rows : FieldRows h r)
    (sel : Selected80 h 1)
    (c2 : Algebra.trdeg ℂ (intrinsic h) = 2 →
        CurvatureTwo h ∨
        (Transcendental ℂ (Third.k h) ∧
          IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧ FastTwo h (Third.k h) (X h)) ∨
        (IsAlgebraic ℂ (Third.k h) ∧ FastTwo h (W h) (U h))) :
    Transcendental ℂ (Third.k h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h))) := by
  have rank : Algebra.trdeg ℂ (intrinsic h) = 2 := by
    rcases sel with ⟨bad,_⟩|⟨_,a⟩|⟨_,O,co,w,v,η,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cases⟩
    · exact False.elim ((by decide : (1:Fin 7) ≠ 0) bad)
    · exact a
    · rcases cases with ⟨bad,_⟩|⟨_,bad⟩
      · exact False.elim ((by decide : (1:Fin 7) ≠ 2) bad)
      · simp only [Fast80,Mode80,show (1:Fin 7) ≠ 3 by decide,
          show (1:Fin 7) ≠ 4 by decide,show (1:Fin 7) ≠ 5 by decide,
          show (1:Fin 7) ≠ 6 by decide,false_and,or_false,and_false,exists_false] at bad
  rcases c2 rank with c|⟨t,q⟩|⟨a,b⟩
  · exact ⟨c.1.transcendental 0,.inl c⟩
  · exact ⟨t,.inr q⟩
  · exact False.elim (no_constantW1 h r rows a b)


theorem witnessW1 (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h))) := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,idn,jet,per,f,mf,alts,rad,nv,ni,
    ap,st,rf,el,di,bd,c3,c2,sel⟩ := bad
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,projectionW1 h r rows sel c2⟩

end QSR.Integration
