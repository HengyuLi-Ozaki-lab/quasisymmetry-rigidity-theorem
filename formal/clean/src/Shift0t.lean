import Jets0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


theorem mK (h : Ready u m) : K₀ h ∈ intrinsic h :=
  add_mem (pow_mem (mass_mem h) 2) (pow_mem ((intrinsic h).algebraMap_mem (m.a:ℂ)) 2)

theorem nK (t : Transcendental ℂ (mass h)) : K₀ h≠0 := by
  intro z
  have eq : mass h^2 = algebraMap ℂ K (- (m.a:ℂ)^2) := by
    rw [map_neg,map_pow]
    exact eq_neg_of_add_eq_zero_left z
  have tr := t.pow (by decide : 0<2)
  rw [eq] at tr
  exact tr (isAlgebraic_algebraMap _)

theorem rates (co : ConstantsIn O)
    (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (still : ∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0)
    (ty : Transcendental ℂ (mass h)) {Y : ResidueField O} (hy : Reduces O (mass h) Y) :
    ∃ r s : K, ∃ ρ : ResidueField O, δ (mass h)=K₀ h*r ∧ δ (δ (mass h))=K₀ h*s ∧
      Reduces O r ρ ∧ Reduces O s (2*Y*ρ^2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nk := nK ty
  let r := δ (mass h)/K₀ h
  have mr : r∈intrinsic h := div_mem (intrinsic_stable h _ (mass_mem h)) (mK h)
  have hr : δ (mass h)=K₀ h*r := (mul_div_cancel₀ _ nk).symm
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ir : r∈O := by
    by_cases n : Y=0
    · have a := co.specialize (m.a:ℂ)
      have den := (hy.pow 2).add (a.pow 2)
      have nz : putConstant co (m.a:ℂ) ≠ 0 :=
        (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
      exact as_member ((still _ (mass_mem h) (as_member hy)).div den (by
        rw [n,zero_pow (by decide : 2≠0),zero_add]
        exact pow_ne_zero 2 nz))
    have inv := (two.mul hy).inv (mul_ne_zero (by norm_num) n)
    have p := O.toSubring.mul_mem (as_member inv) (reg _ (mK h))
    rw [dK] at p
    convert p using 1
    unfold r
    have ny := hy.nonzero n
    field_simp
  obtain ⟨ρ,rd⟩ : ∃ ρ, Reduces O r ρ := ⟨_,Reduces.self (⟨_,ir⟩:O)⟩
  refine ⟨r,2*mass h*r^2+δ r,ρ,hr,?_,rd,?_⟩
  · have d := congrArg (fun z=>δ z) hr
    dsimp only at d
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dK] at d
    rw [d,hr]
    ring
  · have s := ((two.mul hy).mul (rd.pow 2)).add (still _ mr ir)
    rwa [add_zero] at s

theorem rate_z (co : ConstantsIn O)
    (still : ∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0)
    {r : K} (hr : δ (mass h)=K₀ h*r) {Y ρ x R : ResidueField O}
    (hy : Reduces O (mass h) Y) (rd : Reduces O r ρ)
    (hx : Reduces O (X h) x) (hz : Reduces O (Z₀ h) R) :
    R*(Y*ρ-x)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nu : U₀ h ≠ 0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have iz : Z₀ h∈intrinsic h := div_mem (mK h) (pow_mem (intrinsic_jets h 0).1 2)
  have top : K₀ h = Z₀ h*U₀ h := (div_mul_cancel₀ _ nu).symm
  have eq : δ (Z₀ h)=2*Z₀ h*(mass h*r-X h) := by
    have d := congrArg (fun z=>δ z) top
    dsimp only at d
    rw [dK,hr,top,Derivation.leibniz,smul_eq_mul,smul_eq_mul,du] at d
    apply mul_right_cancel₀ nu
    linear_combination -d
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have s := (two.mul hz).mul ((hy.mul rd).sub hx)
  rw [←eq] at s
  have e := s.unique (still _ iz (as_member hz))
  linear_combination e/2

end QSR.Integration.Ord.AxisField.Lower.Time0t

