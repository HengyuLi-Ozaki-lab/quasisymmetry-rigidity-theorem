import AssemblyW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem curve_derivativeW1b (dk : δ (k h) ≠ 0)
    (alg : IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (W h)) :
    ∀ z ∈ Positions h, δ z / δ (k h) ∈ Positions h := by
  let d : Derivation ℂ K K := (δ (k h))⁻¹ • δ
  obtain ⟨mk,mw⟩ := positions_mem h
  have base : IntermediateField.adjoin ℂ ({k h} : Set K) ≤ Positions h :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr mk)
  have ek : d (k h) = 1 := inv_mul_cancel₀ dk
  have ik : d (k h) ∈ Positions h := ek.symm ▸ one_mem (Positions h)
  have iw : d (W h) ∈ Positions h :=
    algebraic_derivative (d:=d) base
      (fun _ hv => Fiber.deriv_span base (by rintro t (rfl : t = k h); exact ik) hv) mw alg
  intro z hz
  rw [div_eq_inv_mul]
  change d z ∈ Positions h
  apply Fiber.deriv_span (T:=Set.range ![k h,W h]) (L:=Positions h) (le_refl _) _ hz
  rintro t ⟨i,rfl⟩
  fin_cases i
  · exact ik
  · exact iw

private theorem realW1b (p q z : ℝ) (np : (p:ℂ) ≠ 0) :
    4*(p:ℂ)^2+((z:ℂ)^3*(q:ℂ))^2 ≠ 0 := by
  have h : p ≠ 0 := Complex.ofReal_ne_zero.mp np
  have a : 0 < 4*p^2+(z^3*q)^2 := by
    have e := sq_pos_of_ne_zero h
    linarith [sq_nonneg (z^3*q)]
  exact_mod_cast a.ne'

theorem nonisoW1b (dk : δ (k h) ≠ 0) :
    4+(k h^3*(δ (j h)/δ (k h)))^2 ≠ 0 := by
  have first : 4*δ (k h)^2+(k h^3*δ (j h))^2 ≠ 0 := by
    change 4*δ (inc (curvature h))^2+(inc (curvature h)^3*δ (inc (AxisField.shear h)))^2 ≠ 0
    rw [δ_inc,δ_inc,← map_pow inc _ 2,← map_pow inc _ 3,← map_mul inc,← map_pow inc _ 2,
      ← map_ofNat inc 4,← map_mul inc,← map_add inc]
    apply inc_ne
    have a : D (curvature h) ≠ 0 := by
      intro bad
      apply dk
      change δ (inc (curvature h)) = 0
      rw [δ_inc,bad,map_zero]
    obtain ⟨s,_,ns⟩ := arc_ne a isOpen_univ Set.univ_nonempty
    intro eq
    have v := congrArg (AxisField.value s) eq
    simp only [map_add,map_mul,map_pow,map_ofNat,map_zero,curvature,AxisField.shear,deriv_lift] at v
    unfold curvature at ns
    rw [deriv_lift] at ns
    exact realW1b (deriv (Pivot.k m) s) (deriv (S m) s) (Pivot.k m s) ns v
  intro bad
  apply first
  rw [← mul_div_assoc,div_pow,add_div' _ _ _ (pow_ne_zero 2 dk),div_eq_zero_iff] at bad
  exact bad.resolve_right (pow_ne_zero _ dk)

def CurveFastW1b : Prop :=
  (∀ z ∈ Positions h, δ z / δ (k h) ∈ Positions h) ∧
    ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O →
    δ (k h) ∉ O ∧ δ (j h) ∉ O ∧
      ∃ κ c : ResidueField O, Reduces O (k h) κ ∧ Reduces O (δ (j h)/δ (k h)) c ∧
        κ ≠ 0 ∧ c ≠ 0 ∧ 4+(κ^3*c)^2 ≠ 0

theorem curve_fastW1b (alg : IsAlgebraic (IntermediateField.adjoin ℂ ({k h} : Set K)) (W h))
    (fast : FastTwo h (k h) (X h)) (dj : δ (j h) ≠ 0) : CurveFastW1b h := by
  have dk : δ (k h) ≠ 0 := by
    intro e
    obtain ⟨_,_,⟨O,_,out,_⟩,_⟩ := fast
    apply out
    rw [X,e,zero_div]
    exact O.zero_mem
  have closed := curve_derivativeW1b h dk alg
  refine ⟨closed,?_⟩
  intro O inc out
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have mc := closed _ mj
  have nc := div_ne_zero dj dk
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have a : δ (k h) ∉ O := by
    intro d
    apply out
    rw [X,div_eq_mul_inv]
    exact O.toSubring.mul_mem d (inc _ (inv_mem mk))
  have b : δ (j h) ∉ O := by
    intro d
    apply a
    have e := O.toSubring.mul_mem d (inc _ (inv_mem mc))
    rw [inv_div,mul_div_cancel₀ _ dj] at e
    exact e
  obtain ⟨κ,nκ,rk⟩ := base_unit67 inc ⟨_,mk⟩ (fun q => nk (congrArg Subtype.val q))
  obtain ⟨c,nc',rc⟩ := base_unit67 inc ⟨_,mc⟩ (fun q => nc (congrArg Subtype.val q))
  refine ⟨a,b,κ,c,rk,rc,nκ,nc',?_⟩
  have u := add_mem (natCast_mem (Positions h) 4) (pow_mem (mul_mem (pow_mem mk 3) mc) 2)
  obtain ⟨w,nw,rw'⟩ := base_unit67 inc ⟨_,u⟩ (fun q => nonisoW1b h dk (congrArg Subtype.val q))
  have co : ConstantsIn O := fun x => inc _ ((Positions h).algebraMap_mem x)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  rw [← rw'.unique (four.add (((rk.pow 3).mul rc).pow 2))]
  exact nw

end QSR.Integration.Ord.AxisField.Lower
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem witness_slopeW1b (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h) ∧ δ (Third.j h) ≠ 0 ∧ CurveFastW1b h)) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,arms⟩ := witnessW1b bad
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,?_⟩
  rcases arms with c|⟨q,f,dj⟩
  · exact Or.inl c
  · exact Or.inr ⟨q,f,dj,curve_fastW1b h q f dj⟩

end QSR.Integration
