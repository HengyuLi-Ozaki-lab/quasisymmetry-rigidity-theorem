import FiniteAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



theorem rationalLift (co : ConstantsIn O) {w : ResidueField O} (rw : Reduces O (W h) w)
    (base : ∀ z ∈ FW1g h, z∈O)
    {x : K} (mx : x ∈ FW1g h) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ∃ r ∈ IntermediateField.adjoin ℂ {w}, Reduces O x r := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let F := IntermediateField.adjoin ℂ {w}
  refine IntermediateField.adjoin_induction ℂ
      (p:=fun z _ => ∃ r∈F, Reduces O z r) ?_ ?_ ?_ ?_ ?_ mx
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    exact ⟨w,IntermediateField.mem_adjoin_simple_self _ _,rw⟩
  · intro a
    exact ⟨_,F.algebraMap_mem a,co.specialize a⟩
  · rintro z t _ _ ⟨r,mr,hr⟩ ⟨s,ms,hs⟩
    exact ⟨_,add_mem mr ms,hr.add hs⟩
  · rintro z hz ⟨r,mr,hr⟩
    by_cases nz : z=0
    · rw [nz,inv_zero]
      exact ⟨_,zero_mem _,Reduces.zero O⟩
    have nr : r ≠ 0 := by
      intro eq
      rw [eq] at hr
      have bad := smulW1f hr (base _ (inv_mem hz))
      rw [mul_inv_cancel₀ nz] at bad
      exact zero_ne_one (bad.unique (Reduces.one O))
    exact ⟨_,inv_mem mr,hr.inv nr⟩
  · rintro z t _ _ ⟨r,mr,hr⟩ ⟨s,ms,hs⟩
    exact ⟨_,mul_mem mr ms,hr.mul hs⟩

def Divides (R : Subring K) (a b z : K) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, z = a*x + b*y

def Splits (h : Ready u m) (R : Subring K) : Prop :=
  ∀ v∈R, ∃ f∈FW1g h, Divides R (uA h) (vA h) (v-f)

def Forces (h : Ready u m) (R : Subring K) : Prop :=
  ∃ c∈FW1g h, c≠0 ∧ Divides R ((uA h)^2) (vA h) (uA h*c)

theorem exclude (fin : CurvatureTwo h) (base : ∀ z ∈ FW1g h, z∈O)
    (co : ConstantsIn O) {w : ResidueField O} (rw : Reduces O (W h) w)
    (st : Reduces O (k h)⁻¹ 0) (nt : torque h≠0)
    (su : Reduces O (uA h) 0) (sv : Reduces O (vA h) 0)
    (limit : NotNext h co w)
    (R : Subring K) (lo : ∀ z ∈ FW1g h, z ∈ R) (hi : ∀ z ∈ R, z∈O)
    (mu : uA h ∈ R) (mv : vA h ∈ R)
    (split : Splits h R) (force : Forces h R) : False := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nv : vA h≠0 := pow_ne_zero _ (div_ne_zero nk nt)
  have nu : uA h≠0 := div_ne_zero nt (pow_ne_zero _ nk)
  obtain ⟨n,hn,sm⟩ := finite fin base st nt su sv
  have step : ∀ i : ℕ, i ≠ 0 → ∃ x∈R, Reduces O x 0 ∧ ∃ y∈R,
      uA h = uA h*x + vA h^i*y := by
    intro i
    induction i with
    | zero => exact fun z => (z rfl).elim
    | succ i ih =>
      intro _
      by_cases i0 : i=0
      · subst i
        obtain ⟨c,hc,nc,x,mx,y,my,hxy⟩ := force
        have ic := lo _ (inv_mem hc)
        refine ⟨uA h*(x*c⁻¹),R.mul_mem mu (R.mul_mem mx ic),
          smulW1f su (hi _ (R.mul_mem mx ic)),y*c⁻¹,R.mul_mem my ic,?_⟩
        field_simp
        linear_combination hxy
      obtain ⟨x,mx,sx,y,my,eq⟩ := ih i0
      obtain ⟨f,mf,t,mt,r,mr,e⟩ := split _ my
      have aux : Reduces O (vA h^i) 0 := by simpa only [zero_pow i0] using sv.pow i
      have f0 : f=0 := by
        classical
        by_contra nf
        obtain ⟨z,mz,rz⟩ := rationalLift co rw base mf
        have nz : z≠0 := by
          intro ze
          rw [ze] at rz
          have bad := smulW1f rz (base _ (inv_mem mf))
          rw [mul_inv_cancel₀ nf] at bad
          exact zero_ne_one (bad.unique (Reduces.one O))
        have ly := rz.add ((smulW1f su (hi _ mt)).add (smulW1f sv (hi _ mr)))
        rw [←e,show f+(y-f)=y by ring,zero_add,add_zero] at ly
        have ex := (Reduces.one O).sub sx
        rw [sub_zero] at ex
        have ne := ex.nonzero one_ne_zero
        have ry := ly.div ex one_ne_zero
        rw [div_one] at ry
        have ey : y/(1-x) = uA h / vA h^i := by
          field_simp
          linear_combination -eq
        rw [ey,←ratio_eq] at ry
        exact limit _ _ ry nz mz
      refine ⟨x+vA h^i*t,R.add_mem mx (R.mul_mem (R.pow_mem mv i) mt),?_,r,mr,?_⟩
      · simpa only [zero_add] using sx.add (smulW1f aux (hi _ mt))
      · rw [f0,sub_zero] at e
        linear_combination eq + (vA h^i)*e
  obtain ⟨x,mx,sx,y,my,eq⟩ := step n hn
  have s := sx.add (smulW1f sm (hi _ my))
  have e : x+vA h^n/uA h*y=1 := by
    field_simp
    linear_combination -eq
  rw [e,zero_add] at s
  exact zero_ne_one (s.unique (Reduces.one O))

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
