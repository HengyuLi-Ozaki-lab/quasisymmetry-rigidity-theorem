import TransferW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

open Polynomial in
private theorem rootW1b {F : Type} [Field F] [Algebra ℂ F] {x : F} (alg : IsAlgebraic ℂ x) :
    ∃ q : ℂ, algebraMap ℂ F q = x := by
  have hi := alg.isIntegral
  have hq : (minpoly ℂ x).leadingCoeff = 1 := minpoly.monic hi
  have hd : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have a : aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [eq_X_add_C_of_degree_eq_one hd,hq,C_1,one_mul,aeval_add,aeval_X,aeval_C,
    add_eq_zero_iff_eq_neg] at a
  exact ⟨-((minpoly ℂ x).coeff 0), (map_neg _ _).trans a.symm⟩

open Polynomial in
private theorem quarticW1b {F : Type} [Field F] [Algebra ℂ F] {x : F}
    (g : 4*x^4-17*x^3+27*x^2+3*x-25=0) :
    ∃ q : ℂ, algebraMap ℂ F q = x ∧ -3*q^3+13*q^2+4*q-40≠0 := by
  have alg : IsAlgebraic ℂ x := by
    refine ⟨4*Polynomial.X^4-17*Polynomial.X^3+27*Polynomial.X^2+3*Polynomial.X-25,?_,?_⟩
    · intro z
      have t := congrArg (eval (0:ℂ)) z
      norm_num at t
    · simpa only [map_mul,map_add,map_sub,map_ofNat,map_pow,aeval_X] using g
  obtain ⟨q,rfl⟩ := rootW1b alg
  refine ⟨q,rfl,?_⟩
  have a : 4*q^4-17*q^3+27*q^2+3*q-25=0 := by
    apply (algebraMap ℂ F).injective
    simpa only [map_mul,map_add,map_sub,map_ofNat,map_pow,map_zero] using g
  intro b
  apply (by norm_num : (73437020:ℂ) ≠ 0)
  linear_combination (-432543*q^2+872248*q+3062044)*a +
    (-576724*q^3+1114937*q^2-690472*q-3749703)*b

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem no_poleW1b (rows : FieldRows h r) (dj : δ (j h)=0) {O : ValuationSubring K}
    (inc : ∀ x ∈ Positions h, x ∈ O) : X h ∈ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_contra bad
  obtain ⟨ε,one,_,zero⟩ := pole_inverse bad
  have se : Reduces O (ε:K) 0 := ⟨ε,rfl,zero⟩
  have co : ConstantsIn O := fun x => inc _ ((Positions h).algebraMap_mem x)
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have uk : (⟨k h,mk⟩ : Positions h) ≠ 0 := by
    intro c
    exact nk (congrArg Subtype.val c)
  obtain ⟨κ,nκ,rk⟩ := base_unit67 inc _ uk
  change Reduces O (k h) κ at rk
  have rj := Reduces.self (⟨_,inc _ mj⟩:O)
  have one' : (ε:K)*δ (k h)=k h := by
    rw [← (div_mul_cancel₀ (δ (k h)) nk),← mul_assoc]
    exact (congrArg (· * k h) one).trans (one_mul _)
  obtain ⟨v,g,q⟩ := transferW1b h r rows dj co rk nκ rj se one'
  obtain ⟨d,rfl,nb⟩ := quarticW1b g
  let C := 3*d^3-15*d^2+5*d-9
  let D := (m.a:ℂ)*(-3*d^3+13*d^2+4*d-40)
  have nd : D ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr m.a_ne) nb
  let i := algebraMap ℂ K
  have ic : i C ∈ Positions h := (Positions h).algebraMap_mem _
  have id' : i D ∈ Positions h := (Positions h).algebraMap_mem _
  have ia : i (m.a:ℂ) ∈ Positions h := (Positions h).algebraMap_mem _
  have ib : i (m.b:ℂ) ∈ Positions h := (Positions h).algebraMap_mem _
  have eq : i C*k h^4*(i (m.b:ℂ)+i (m.a:ℂ)*j h^2)+i D=0 := by
    by_contra nz
    have mem := add_mem (mul_mem (mul_mem ic (pow_mem mk 4)) (add_mem ib
      (mul_mem ia (pow_mem mj 2)))) id'
    obtain ⟨w,nw,pw⟩ := base_unit67 inc ⟨_,mem⟩ (fun q => nz (congrArg Subtype.val q))
    apply nw
    have sm := (((co.specialize C).mul (rk.pow 4)).mul
      ((co.specialize (m.b:ℂ)).add ((co.specialize (m.a:ℂ)).mul (rj.pow 2)))).add (co.specialize D)
    have te := pw.unique sm
    rw [te]
    unfold C D
    simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
    exact q
  have rate := congrArg δ eq
  unfold i at rate
  simp only [map_add,map_zero,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_algebraMap,
    dj,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 4-1=3 by decide,mul_zero,zero_mul,add_zero,
    zero_add] at rate
  have force : 4*δ (k h)*i D = 0 := by
    unfold i at *
    linear_combination 4*δ (k h)*eq - k h*rate
  have dz : δ (k h) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp force).resolve_right ((map_ne_zero _).mpr nd))).resolve_left
      (by norm_num)
  apply bad
  rw [X,dz,zero_div]
  exact O.zero_mem


theorem fast_shearW1b (rows : FieldRows h r) (fast : FastTwo h (k h) (X h)) :
    δ (j h) ≠ 0 ∧ Transcendental ℂ (W h) := by
  obtain ⟨_,_,⟨O,inc,out,_⟩,_⟩ := fast
  have nd : δ (j h) ≠ 0 := fun dj => out (no_poleW1b h r rows dj inc)
  refine ⟨nd,?_⟩
  intro alg
  obtain ⟨c,hc⟩ := rootW1b alg
  have dw : δ (W h) = 0 := by rw [← hc,Derivation.map_algebraMap]
  rw [shear,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul,
    mul_zero,add_zero] at dw
  exact (mul_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)) nd) dw

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem witnessW1b (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h) ∧ δ (Third.j h) ≠ 0)) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,arms⟩ := witnessW1 bad
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,?_⟩
  rcases arms with c|⟨q,f⟩
  · exact ⟨c.1.transcendental 1,Or.inl c⟩
  · obtain ⟨dj,tw⟩ := fast_shearW1b h r rows f
    exact ⟨tw,Or.inr ⟨q,f,dj⟩⟩

end QSR.Integration
