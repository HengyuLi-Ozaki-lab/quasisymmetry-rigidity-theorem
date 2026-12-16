import JetW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem positiveRatW0l {F : Type} [Field F] [CharZero F] {x : ℚ} (h : PosIW1i (x:F)) :
    0<x := by
  obtain ⟨v,pv,eq⟩ := h
  have e : x=v := by exact_mod_cast eq
  rwa [e]

theorem rateUW0l (g : PeakDataW0l h O η R) {q : ℚ} (eq : R=(q:ResidueField O))
    {z : ResidueField O} (hv : Reduces O (η*V76 h) z) (nz : z≠0) :
    Reduces O (η*k h^2*U h) (-z/2) ∧
    (Reduces O (U h) 0 ↔ q<2) ∧ (U h∉O ↔ 2<q) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let s := η*k h^2
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns : s≠0 := mul_ne_zero g.ne (pow_ne_zero 2 nk)
  have ms : s∈intrinsic h := mul_mem g.me (pow_mem mk 2)
  have d : Reduces O (η*δ s/s) (2-R) := logScaleW0l g.toClockW0j
  have tiny : Reduces O (η*(realInclusion m.a*realInclusion m.lam-(realInclusion m.a)^2*((k h)⁻¹)^2)) 0 :=
    smulW1f g.te (O.toSubring.sub_mem (O.toSubring.mul_mem (g.co _) (g.co _))
      (O.toSubring.mul_mem (O.pow_mem (g.co _) 2) (O.pow_mem (as_member g.st) 2)))
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have hu : Reduces O (s*U h) (-z/2) := by
    have law := shear_law h
    change δ (W h)+realInclusion m.a*realInclusion m.b+W h^2 =
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*U h at law
    have rel : S74 h = realInclusion m.a*realInclusion m.lam/k h^2-
        (realInclusion m.a)^2/k h^4-2*U h := by
      rw [S74,show q68 h = realInclusion m.a*realInclusion m.b from rfl]
      linear_combination law
    have t := (tiny.sub hv).div two two_ne_zero
    rw [zero_sub] at t
    convert t using 1
    unfold s
    rw [V76,rel,inv_pow,←div_eq_mul_inv]
    field_simp
    ring_nf
    rw [inv_pow,←div_eq_mul_inv]
    field_simp
    ring
  have choose : -z/2≠0 := div_ne_zero (neg_ne_zero.mpr nz) two_ne_zero
  refine ⟨hu,?_⟩
  by_cases reg : U h∈O
  · obtain ⟨u,ru⟩ : ∃ u, Reduces O (U h) u := ⟨_,Reduces.self (⟨_,reg⟩:O)⟩
    by_cases van : u=0
    · subst u
      have bad : s∉O := by
        intro i
        apply choose
        rw [mul_comm] at hu
        exact hu.unique (smulW1f ru i)
      obtain ⟨v,one,_,sm⟩ := pole_inverse bad
      have ri : Reduces O s⁻¹ 0 := ⟨v,eq_inv_of_mul_eq_one_left one,sm⟩
      have pos := g.strict _ (inv_mem ms) (inv_ne_zero ns) ri _ (logInvW1jS ns d)
      rw [neg_neg,eq] at pos
      have gt : q<2 := by
        apply sub_pos.mp
        apply positiveRatW0l (F:=ResidueField O)
        push_cast
        exact pos
      exact ⟨iff_of_true ru gt,iff_of_false (not_not.mpr reg) (not_lt.mpr gt.le)⟩
    have val := hu.div ru van
    rw [mul_div_cancel_right₀ _ (ru.nonzero van)] at val
    have rv := g.still _ ms (as_member val)
    have t := d.mul val
    rw [div_mul_cancel₀ _ ns] at t
    have z0 := (mul_eq_zero.mp (t.unique rv)).resolve_right (div_ne_zero choose van)
    rw [eq] at z0
    have tq : 2=q := by exact_mod_cast (sub_eq_zero.mp z0)
    exact ⟨iff_of_false (fun tiny => van (ru.unique tiny)) (by linarith),
      iff_of_false (not_not.mpr reg) (by linarith)⟩
  obtain ⟨v,one,_,sm⟩ := pole_inverse reg
  have ri : Reduces O (U h)⁻¹ 0 := ⟨v,eq_inv_of_mul_eq_one_left one,sm⟩
  have rs := smulW1f ri (as_member hu)
  have nu : U h≠0 := by intro h0;exact reg (h0.symm ▸ O.zero_mem)
  rw [mul_left_comm,inv_mul_cancel₀ nu,mul_one] at rs
  have pos := g.strict _ ms ns rs _ d
  rw [neg_sub,eq] at pos
  have gt : 2<q := by
    apply sub_pos.mp
    apply positiveRatW0l (F:=ResidueField O)
    push_cast
    exact pos
  exact ⟨iff_of_false (fun tiny => reg (as_member tiny)) (not_lt.mpr gt.le),iff_of_true reg gt⟩

end QSR.Integration.Ord.AxisField.Lower
