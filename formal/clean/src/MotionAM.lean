import MoveAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem motion {v₀ t p c q e : ResidueField O}
    (f : FaceW2 h O co v₀ t p c q e) (mv : c≠p)
    (nr : 1+(t*v₀)^2/(putConstant co (m.a:ℂ))^2≠0)
    (rel : p+((t*v₀)^2/(putConstant co (m.a:ℂ))^2)*c=0)
    (conic : ((t*v₀)^2/(putConstant co (m.a:ℂ))^2)*(c^2+4*c+2)=2)
    (ce : e= -c*(c+2)) :
    ∃ u v : ResidueField O,
      (2*putConstant co (m.a:ℂ))*u= -2*(t*v₀) ∧ p= -u*v ∧
      2*u^2+4*u*v+v^2-2=0 ∧ 2*u+v≠0 ∧ v≠0 ∧
      Pair74 h O (X h)⁻¹ 1 u ((1+u^2)*v) ∧
      Pair74 h O (X h)⁻¹ 1 v (-2*v+u*v^2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  let u₁ := -(t*v₀/a)
  let v := u₁*c
  have na : a ≠ 0 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nu : u₁≠0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero f.nt f.nv) na)
  have ep : u₁^2=(t*v₀)^2/(putConstant co (m.a:ℂ))^2 := by
    unfold u₁ a
    rw [neg_sq,div_pow]
  rw [← ep] at nr rel conic
  have hp : p= -u₁*v := by
    unfold v
    linear_combination rel
  have eq : 2*u₁^2+4*u₁*v+v^2-2=0 := by
    unfold v
    linear_combination conic
  have nz : 2*u₁+v≠0 := by
    intro z
    apply nr
    linear_combination ((2*u₁+v)/2)*z - (1/2)*eq
  have nv : v≠0 := by
    intro z
    apply mv
    have k := (mul_eq_zero.mp z).resolve_left nu
    rw [hp,k,z,mul_zero]
  have du : Pair74 h O (X h)⁻¹ 1 u₁ ((1+u₁^2)*v) := by
    have j := negPair74 (divW1e f.dz (Pair74.cst co (m.a:ℂ)) na)
    change Pair74 h O (X h)⁻¹ 1 u₁ _ at j
    convert j using 1
    rw [hp]
    unfold v u₁ a
    ring
  have dv : Pair74 h O (X h)⁻¹ 1 v (-2*v+u₁*v^2) := by
    convert du.times f.dc using 1
    rw [ce]
    unfold v
    ring
  refine ⟨u₁,v,?_,hp,eq,nz,nv,du,dv⟩
  change 2*a*(-(t*v₀/a)) = _
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.CrossAM
