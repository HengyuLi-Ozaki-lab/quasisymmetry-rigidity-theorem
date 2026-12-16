import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

def ExactW1e : Prop :=
  ∃ U C : K, U ≠ 0 ∧ C ≠ 0 ∧ C+2 ≠ 0 ∧ conjugateK U = U ∧ conjugateK C = C ∧
  k h^3*(δ (j h)/δ (k h))=U ∧ U^2*(C^2+4*C+2)=8 ∧
  k h*(δ (k h))⁻¹ * δ U = U*C*(1+U^2/4) ∧
  k h*(δ (k h))⁻¹ * δ C= -C*(C+2)

private theorem liftRateW1e {U C η : K} (nu : U ≠ 0) (np : C+2 ≠ 0)
    (eq : U^2*(C^2+4*C+2)=8) (du : η * δ U = U*C*(1+U^2/4)) :
    η * δ C= -C*(C+2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have diff := congrArg δ eq
  simp only [Derivation.leibniz, Derivation.leibniz_pow,map_add,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,derivative_numeral δ 2,derivative_numeral δ 4,derivative_numeral δ 8,
    show 2-1=1 by decide] at diff
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 nu)) np)
  linear_combination η*diff - 2*U*(C^2+4*C+2)*du - (U^2*C/2)*eq

theorem liftW1e (curve : CurveFastW1b h) (inc : ∀ z ∈ Positions h, z ∈ O)
    (dk : δ (k h) ≠ 0) (co : ConstantsIn O) {u d p c : ResidueField O}
    (ru : Reduces O (k h^3*(δ (j h)/δ (k h))) u)
    (rd : Reduces O (k h^4*(δ (δ (j h)/δ (k h))/δ (k h))) d)
    (nu : u ≠ 0) (nq : 4+u^2 ≠ 0)
    (defc : c = p+3+d/u) (mv : c≠p)
    (sh : p+(u/2)^2*c=0) (eq : (u/2)^2*(c^2+4*c+2)=2) :
    ExactW1e h := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  let q := δ (j h)/δ (k h)
  let U := k h^3*q
  let M := k h^4*(δ q/δ (k h))
  let V := 4+U^2
  let C := 4*(3+M/U)/V
  have num (i : ℕ) : Reduces O (i:K) (i:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (i:ℂ)
  have t2 := num 2
  have t3 := num 3
  have t4 := num 4
  have t8 := num 8
  simp only [Nat.cast_ofNat] at t2 t3 t4 t8
  have v : Reduces O V (4+u^2) := t4.add (ru.pow 2)
  have rc : Reduces O C c := by
    have idc : 4*(3+d/u)/(4+u^2)=c := by
      apply (div_eq_iff nq).mpr
      linear_combination -4*defc-4*sh
    have w := (t4.mul (t3.add (rd.div ru nu))).div v nq
    rw [idc] at w
    exact w
  have un : U≠0 := by
    intro e
    apply nu
    change Reduces O U u at ru
    rw [e] at ru
    exact ru.unique (Reduces.zero O)
  have vn : V≠0 := by
    intro e
    apply nq
    rw [e] at v
    exact v.unique (Reduces.zero O)
  have cn : C≠0 := by
    intro n
    rw [n] at rc
    have zero := rc.unique (Reduces.zero O)
    apply mv
    linear_combination (1+(u/2)^2)*zero-sh
  have cp : C+2≠0 := by
    intro n
    have w := rc.add t2
    rw [n] at w
    have ne : c = -2 := by linear_combination w.unique (Reduces.zero O)
    rw [ne] at eq
    apply nq
    linear_combination -2*eq
  have ck : conjugateK (k h) = k h :=
    conjugateK_real (g:=Pivot.k mark) (fun _ => rfl)
  have cj : conjugateK (j h) = j h :=
    conjugateK_real (g:=S mark) (fun _ => rfl)
  have rU : conjugateK U=U := by
    unfold U q
    simp only [map_mul,map_div₀,map_pow,conjugateK_delta,ck,cj]
  have rC : conjugateK C=C := by
    unfold C V M q
    simp only [map_mul,map_div₀,map_pow,map_add,map_ofNat,conjugateK_delta,ck,cj,rU]
  obtain ⟨mk,mw⟩ := positions_mem h
  have mq : q ∈ Positions h := curve.1 _ (shear_first h mk mw).1
  have memU : U ∈ Positions h := mul_mem (pow_mem mk 3) mq
  have memM : M ∈ Positions h := mul_mem (pow_mem mk 4) (curve.1 _ mq)
  have memC : C ∈ Positions h := div_mem (mul_mem (natCast_mem _ 4)
    (add_mem (natCast_mem _ 3) (div_mem memM memU))) (add_mem (natCast_mem _ 4) (pow_mem memU 2))
  have law : U^2*(C^2+4*C+2)=8 := by
    have mem : U^2*(C^2+4*C+2)-8 ∈ Positions h :=
      sub_mem (mul_mem (pow_mem memU 2) (add_mem (add_mem (pow_mem memC 2)
        (mul_mem (natCast_mem _ 4) memC)) (natCast_mem _ 2))) (natCast_mem _ 8)
    have w := ((ru.pow 2).mul (((rc.pow 2).add (t4.mul rc)).add t2)).sub t8
    have e : u^2*(c^2+4*c+2)-8=0 := by linear_combination 4*eq
    rw [e] at w
    apply sub_eq_zero.mp
    by_contra bad
    obtain ⟨l,nl,rl⟩ := base_unit67 inc ⟨_,mem⟩ (fun t => bad (congrArg Subtype.val t))
    exact nl (rl.unique w)
  have du : k h*(δ (k h))⁻¹ * δ U = U*C*(1+U^2/4) := by
    have id : U*C*(1+U^2/4) = 3*U+M := by
      have e : C*(4+U^2)=4*(3+M/U) := div_mul_cancel₀ _ vn
      linear_combination (U/4)*e + div_mul_cancel₀ M un
    rw [id]
    unfold U M
    rw [Derivation.leibniz,Derivation.leibniz_pow]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide]
    field_simp
    ring
  exact ⟨U,C,un,cn,cp,rU,rC,rfl,law,du,liftRateW1e un cp law du⟩

end QSR.Integration.Ord.AxisField.Lower
