import CenterGn

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.BoundedGn
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}

theorem offset {C j : ℝ} (hC : Spectrum0x.P h=realInclusion C)
    (hj : Bound0y.A h r=realInclusion j) {co : ConstantsIn O}
    (v : Bound0y.Result h r O co) :
    j=0 ∧ r.p₂ 1=0 ∧ (Bound0y.diff m r=2 ∨ Bound0y.diff m r=1) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  obtain ⟨q,w,x,t,s,b,y,u,_,rv,ra,_,_,_,ey,first⟩ := v
  have sq : w^2= -φ (m.a*m.b) := by
    change w^2= -putConstant co ((m.a*m.b:ℝ):ℂ)
    rw [Complex.ofReal_mul]
    exact u.base.sq
  rw [hC] at rv
  rw [hj] at ra
  have rt : b=φ j := ra.unique (co.specialize (j:ℂ))
  have rs : s=φ C := rv.unique (co.specialize (C:ℂ))
  subst b s
  refine ⟨zero φ (l:=m.lam) (K₀:=r.K₀) (C:=C) (ξ:=Bound0y.tag m r) (v:=t)
    m.laws.elliptic sq ey ?_,q,?_⟩
  · rcases first with ⟨e,_,_,y⟩|⟨e,_,c,y⟩
    · exact .inl ⟨e,y⟩
    exact .inr ⟨e,c,y⟩
  rcases first with ⟨_,d,_⟩|⟨_,d,_⟩
  · exact .inl d
  exact .inr d

theorem angular {C d : ℝ} (hC : Spectrum0x.P h=realInclusion C)
    (ty : Transcendental ℂ (mass h)) (hd : 2*X h=realInclusion d*W h) :
    FaceZ.torque h=realInclusion m.lam/2+(realInclusion d-2)*realInclusion C/(4*realInclusion m.a)-
      realInclusion d*realInclusion m.a/(2*(k h)^2) := by
  have n : W h≠0 := by
    intro z
    apply ty
    rw [mass,z,mul_zero]
    exact isAlgebraic_zero
  have eq := Spectrum0x.dP h
  rw [hC,deltaR0h,hd,show 4*X h=2*(realInclusion d*W h) by linear_combination 2*hd] at eq
  have j : 4*realInclusion m.a*FaceZ.torque h =
      2*realInclusion m.a*realInclusion m.lam+(realInclusion d-2)*realInclusion C-
        2*realInclusion d*(realInclusion m.a)^2*(k h)⁻¹^2 := by
    apply mul_left_cancel₀ n
    linear_combination eq
  have na := (map_ne_zero realInclusion).mpr m.a_ne
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  field_simp at j ⊢
  linear_combination 4*j

theorem structure_of_slow (spec : Spectrum0x.Spectrum h r) (bounded : Bound0y.Consequences h r)
    (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h))
    (fin : Finite h) (sl : Slow h) :
    ∃ C : ℝ, Spectrum0x.P h=realInclusion C ∧ r.p₂ 1=0 ∧
      ((Bound0y.diff m r=2 ∧ X h=W h ∧ FaceZ.torque h=realInclusion m.lam/2-realInclusion m.a/(k h)^2) ∨
       (Bound0y.diff m r=1 ∧ X h=W h/2 ∧ FaceZ.torque h=realInclusion m.lam/2-
          realInclusion C/(4*realInclusion m.a)-realInclusion m.a/(2*(k h)^2))) := by
  obtain ⟨C,j,hC,hj⟩ := constants spec bounded fin sl
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have g := sl O co out
  obtain ⟨rfl,q,d⟩ := offset hC hj (bounded O co out g.1 g.2).1
  have a : 2*X h=realInclusion (Bound0y.diff m r)*W h := by
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    rw [Bound0y.A,map_zero] at hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (pow_ne_zero 2 nk))
  have b := angular hC ty a
  refine ⟨C,hC,q,?_⟩
  rcases d with d|d
  · rw [d,map_ofNat] at a b
    exact .inl ⟨d,mul_left_cancel₀ two_ne_zero a,by rw [b];ring⟩
  rw [d,map_one] at a b
  refine .inr ⟨d,by linear_combination a/2,?_⟩
  rw [b]
  ring

end QSR.Integration.Ord.AxisField.Lower.BoundedGn
