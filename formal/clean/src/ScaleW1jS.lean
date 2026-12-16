import EndW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η L : K} {R z : ResidueField O}

theorem logInvW1jS {γ : K} (ng : γ≠0) {y : ResidueField O}
    (dg : Reduces O (η*δ γ/γ) y) :
    Reduces O (η*δ γ⁻¹/γ⁻¹) (-y) := by
  convert dg.neg using 1
  rw [Derivation.leibniz_inv,smul_eq_mul]
  field_simp
  ring

theorem logScaleW1jS (g : MovingW1i h O η R) :
    Reduces O (η*δ (η*k h^2)/(η*k h^2)) (2-R) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := g.ne
  have a : Reduces O (η*X h) 1 := by rw [g.one]; exact Reduces.one O
  convert (a.add a).add g.de using 1
  · rw [sq,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul,X]
    field_simp
    ring
  · ring

theorem logStepW1jS (g : MovingW1i h O η R) {γ : K} (ng : γ≠0)
    {y : ResidueField O} (dg : Reduces O (η*δ γ/γ) (-y)) :
    Reduces O (η*δ (γ*η)/(γ*η)) (-(y+R)) := by
  rw [neg_add]
  convert dg.add g.de using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have ne := g.ne
  field_simp
  ring

theorem jetThirdW1jS (g : MovingW1i h O η R) {γ : K} (mg : γ∈intrinsic h)
    (ng : γ≠0) (mL : L∈intrinsic h) {y : ResidueField O}
    (dg : Reduces O (η*δ γ/γ) (-y)) (vz : Reduces O (γ*L) z) :
    Reduces O (γ*η*δ L) (y*z) ∧
    Reduces O (γ*η^2*δ (δ L)) ((y+R)*y*z) ∧
    Reduces O (γ*η^3*δ (δ (δ L))) ((y+2*R)*(y+R)*y*z) := by
  have j1 := jetW1i h g.still mg ng mL dg vz
  obtain ⟨j2,j3⟩ := jet2W1i h g.still g.me g.ne (mul_mem mg g.me)
    (mul_ne_zero ng g.ne) (intrinsic_stable h _ mL) g.de (logStepW1jS g ng dg) j1
  refine ⟨j1,?_,?_⟩
  · convert j2 using 1 <;> ring
  · convert j3 using 1 <;> ring

theorem smallW1jS (g : MovingW1i h O η R) (mL : L∈intrinsic h)
    (vz : Reduces O (L/(η*k h^2)) z) :
    Reduces O (η*δ L/(η*k h^2)) ((2-R)*z) ∧
    Reduces O (η^2*δ (δ L)/(η*k h^2)) (2*(2-R)*z) ∧
    Reduces O (η^3*δ (δ (δ L))/(η*k h^2)) (2*(2-R)*(2+R)*z) := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns := mul_ne_zero g.ne (pow_ne_zero 2 nk)
  rw [div_eq_inv_mul] at vz
  obtain ⟨j1,j2,j3⟩ := jetThirdW1jS g (inv_mem (mul_mem g.me (pow_mem mk 2)))
    (inv_ne_zero ns) mL (logInvW1jS ns (logScaleW1jS g)) vz
  refine ⟨?_,?_,?_⟩
  · convert j1 using 1 <;> ring
  · convert j2 using 1 <;> ring
  · convert j3 using 1 <;> ring

theorem xthirdW1jS (g : MovingW1i h O η R) :
    Reduces O (η^4*δ (δ (δ (X h)))) (6*R^3) := by
  have low : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h :=
    layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have dp : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  have j3 := (jetThirdW1jS g g.me g.ne mx dp
    (show Reduces O (η*X h) 1 by rw [g.one];exact Reduces.one O)).2.2
  convert j3 using 1 <;> ring

theorem nonzeroW1jS {F : Type} [Field F] [CharZero F] {r y : F}
    (pr : PosIW1i r) (py : PosIW1i (y-(2-r))) : (y+r)*(y+2*r-2)≠0 := by
  obtain ⟨a,ha,rfl⟩ := pr
  obtain ⟨b,hb,hb'⟩ := py
  rw [sub_eq_iff_eq_add.mp hb']
  have v : (b+2)*(b+a)≠0 := by positivity
  have nz : (((b+2)*(b+a):ℚ):F)≠0 := Rat.cast_ne_zero.mpr v
  push_cast at nz
  convert nz using 1
  ring

theorem largeW1jS (g : MovingW1i h O η R) (mL : L∈intrinsic h)
    (pole : L/(η*k h^2)∉O) :
    ∃ y, PosIW1i (y-(2-R)) ∧ Reduces O (η*δ L/L) y ∧
    Reduces O (η^2*δ (δ L)/L) (y*(y+R)) ∧ (y+R)*(y+2*R-2)≠0 := by
  have co : ConstantsIn O := fun z => g.base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns := mul_ne_zero g.ne (pow_ne_zero 2 nk)
  have nL : L≠0 := by intro h0; rw [h0,zero_div] at pole; exact pole O.zero_mem
  obtain ⟨v,t,_,red⟩ := pole_inverse pole
  have vt := eq_inv_of_mul_eq_one_left t
  rw [inv_div] at vt
  have small : Reduces O ((η*k h^2)/L) 0 := ⟨v,vt,red⟩
  obtain ⟨y,dy⟩ : ∃ y, Reduces O (η*δ L/L) y := ⟨_,Reduces.self (⟨_,g.log _ mL⟩:O)⟩
  have d : Reduces O (η*δ ((η*k h^2)/L)/((η*k h^2)/L)) ((2-R)-y) := by
    convert (logScaleW1jS g).sub dy using 1
    rw [div_eq_mul_inv (η*k h^2) L,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    have ne := g.ne
    field_simp
    ring
  have py := g.strict _ (div_mem (mul_mem g.me (pow_mem mk 2)) mL)
    (div_ne_zero ns nL) small _ d
  rw [neg_sub] at py
  refine ⟨y,py,dy,?_,nonzeroW1jS g.pos py⟩
  have j2 := (jet2W1i h g.still g.me g.ne (inv_mem mL) (inv_ne_zero nL)
    mL g.de (logInvW1jS nL dy)
    (show Reduces O (L⁻¹*L) 1 by rw [inv_mul_cancel₀ nL]; exact Reduces.one O)).2
  convert j2 using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
