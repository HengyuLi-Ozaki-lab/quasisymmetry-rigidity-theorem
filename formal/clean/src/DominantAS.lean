import Face6AS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {R ρ : K}
variable {s : ℂ} {co : ConstantsIn O} {a d : ResidueField O}

theorem vertical {F : Type} [_root_.Field F] [CharZero F] {H A : F}
    (v : face4 0 0 0 H A=0) (w : face6 0 0 0 H A=0) : H=0 ∧ A=0 := by
  have pair : H*(H-8*A)=0 := by
    unfold face4 at v
    linear_combination -v/240
  cases mul_eq_zero.mp pair with
  | inl h =>
    rw [h] at w
    have s : A^3=0 := by unfold face6 at w;linear_combination w/44928
    exact ⟨h,pow_eq_zero s⟩
  | inr h =>
    have g : H=8*A := sub_eq_zero.mp h
    rw [g] at w
    have s : A^3=0 := by unfold face6 at w;linear_combination w/6912
    have n : A=0 := pow_eq_zero s
    exact ⟨by rw [g,n,mul_zero],n⟩

theorem sixVertical (b4 : StrongFourth h O s) (c6 : Sixth h O s)
    (ns : putConstant co s≠0)
    (nr : R≠0) (sr : Reduces O R 0)
    (hx : Tiny134 O R ((originX h)^2)) (he : Tiny134 O R ((originE h s)^2))
    (rh : Reduces O (shift h s/R) d)
    (ra : Reduces O (originA h s/R) a) :
    d=0 ∧ a=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have m := crossTiny hx he
  have f := b4.reduce co ns nr sr hx m he rh ra
  have g := c6.reduce co ns nr sr hx m he rh ra
  obtain ⟨p,q⟩ := vertical f g
  exact ⟨p,(div_eq_zero_iff.mp q).resolve_right ns⟩

theorem swapTiny {x y : K} (l : x/y∉O) : x≠0 ∧ Tiny134 O x y := by
  have n : x≠0 := by intro h;rw [h,zero_div] at l;exact l O.zero_mem
  obtain ⟨e,inv,_,se⟩ := pole_inverse l
  have i : Reduces O ((x/y)⁻¹) 0 := ⟨e,eq_inv_of_mul_eq_one_left inv,se⟩
  rw [inv_div] at i
  exact ⟨n,i⟩

theorem passDen {x y r : K} (ny : y≠0) (i : x/y∈O) (j : Tiny134 O r y) :
    Tiny134 O r x := by
  have t := j.mul i
  rwa [div_mul_cancel₀ _ ny] at t

theorem passMem {x y r : K} (ny : y≠0) (i : x/y∈O) (j : y/r∈O) : x/r∈O := by
  have t := O.toSubring.mul_mem i j
  rwa [div_mul_div_comm,mul_comm x y,mul_div_mul_left _ _ ny] at t

noncomputable def Bounded (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let H := shift h s
  let A := originA h s
  let x := originX h
  let E := originE h s
  ∀ ρ : K, ρ≠0 → x/ρ∈O → E/ρ∈O → H/ρ^2∈O ∧ A/ρ^2∈O

theorem bounded (chart : Chart h O s) (b4 : StrongFourth h O s) (c6 : Sixth h O s)
    (ns : putConstant co s≠0) : Bounded h O s := by
  unfold Bounded
  intro H A x E ρ nz mx me
  have rx : x^2/ρ^2∈O := by rw [←div_pow];exact O.pow_mem mx 2
  have re : E^2/ρ^2∈O := by rw [←div_pow];exact O.pow_mem me 2
  have nz2 := pow_ne_zero 2 nz
  by_cases top : H/A∈O
  · have cap : A/ρ^2∈O := by
      apply Classical.byContradiction;intro noCap
      obtain ⟨na,q⟩ := swapTiny noCap
      have ra : Reduces O (A/A) 1 := by rw [div_self na];exact Reduces.one O
      have rh : Reduces O (H/A) (residue O ⟨_,top⟩) := Reduces.self (⟨_,top⟩:O)
      exact one_ne_zero (sixVertical b4 c6 ns na chart.redA (passDen nz2 rx q)
        (passDen nz2 re q) rh ra).2
    exact ⟨passMem chart.nzA top cap,cap⟩
  obtain ⟨nh,i⟩ := swapTiny top
  have cap : H/ρ^2∈O := by
    apply Classical.byContradiction;intro noCap
    obtain ⟨_,q⟩ := swapTiny noCap
    have rh : Reduces O (H/H) 1 := by rw [div_self nh];exact Reduces.one O
    exact one_ne_zero (sixVertical b4 c6 ns nh chart.redH (passDen nz2 rx q)
      (passDen nz2 re q) rh i).1
  exact ⟨cap,passMem nh (as_member i) cap⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
