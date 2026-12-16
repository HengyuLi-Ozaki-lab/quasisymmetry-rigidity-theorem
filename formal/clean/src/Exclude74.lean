import Ind74
import Motion74
import P74
import H74
import Jets74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η*X h) x) (hy : Reduces O (η*y68 h) 0)
    (hd : Reduces O (η^2*δ (X h)) (4*x^2)) (he : Reduces O (η^2*δ (y68 h)) 0)
    {l : K} {u₀ f : ResidueField O}
    (ra : Reduces O (η/l) u₀) (rb : Reduces O ((k h)⁻¹/l) f)

include co st g hw hu hx hy hd he ra rb in
theorem exclude74 (rows : FieldRows h r)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) (s4 : Reduces O ((k h)⁻¹^4/η^3) 0)
    (nx : x ≠ 0) (nw : w ≠ 0) (nv : v ≠ 0)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      AlgebraicIndependent ℂ ![w,v])
    (nz : u₀ = 1 ∨ f = 1) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let s := -2*v
  let a := putConstant co (m.a:ℂ)
  let c := a*putConstant co (m.b:ℂ)
  have ns : s ≠ 0 := mul_ne_zero (by norm_num) nv
  have na : a ≠ 0 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rc : Reduces O (q68 h) c := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  obtain ⟨hs,ds,j0,dw,b,e⟩ := jets74 h r co st g hw hu hx hy hd he
  obtain ⟨z,zj,eq⟩ := level74 h r co st g hw hu ra rb rows rc hs ns nw b e
  have dz := Jrate74 h r co st g hw hu hx ra rows sm s4 hs ns ds j0 zj
  obtain ⟨ws,cs,us,p,q⟩ := motion74 h co g hw hx hd ra rb dw
  have js : Pair74 h O η ((η/l)^4) z (-(u₀^4*s*w*x)/2) := ⟨_,(mem74 h).2,zj,dz⟩
  have ss : Pair74 h O η 1 s (-2*x*s) :=
    ⟨_,(mem74 h).1,by rw [one_mul];exact hs,by rw [one_mul];exact ds⟩
  obtain ⟨r1,r2⟩ := drift74 h g nx ss ws cs us js p q eq
  have nc : 160*(4*c+7*w^2)-8640*s ≠ 0 := by
    have a₀ := ind74 ((m.a:ℂ)*(m.b:ℂ)) (w:=w) (v:=v) ind
    rw [map_mul] at a₀
    exact a₀
  have uz : u₀ = 0 := by
    by_contra ne
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ne) (pow_ne_zero _ ns)) nc r2
  have f1 := nz.resolve_left (by rw [uz];exact zero_ne_one)
  rw [uz,f1] at r1
  simp [nx,na,show putConstant co (m.a:ℂ) ≠ 0 from na] at r1

end QSR.Integration.Ord.AxisField.Lower
