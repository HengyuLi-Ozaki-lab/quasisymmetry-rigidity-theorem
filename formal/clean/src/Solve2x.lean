import Transport2x
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {A d r s u x y z : K} {R S U X Y Z H : ResidueField O}

theorem leading (a : Reduces O A 0) (na : A ≠ 0) (q : Reduces O (d/A) H)
    (hr : Reduces O r R) (hs : Reduces O s S) (hu : Reduces O u U)
    (e : r*d^3+s*(d*A)+u*A^2=0) : S*H+U=0 := by
  have hit := (((hr.mul a).mul (q.pow 3)).add (hs.mul q)).add hu
  have eq : r*A*(d/A)^3+s*(d/A)+u=0 := by
    field_simp
    linear_combination A^2 * e
  rw [eq,mul_zero,zero_mul,zero_add] at hit
  exact hit.unique (Reduces.zero O)

theorem solve (a : Reduces O A 0) (na : A ≠ 0)
    (hr : Reduces O r R) (hs : Reduces O s S) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hz : Reduces O z Z)
    (e : r*d^3+s*(d*A)+u*A^2=0) (f : x*d^3+y*(d*A)+z*A^2=0)
    (pivot : R*Y-X*S≠0) :
    ∃ H, Reduces O (d/A) H ∧ S*H+U=0 ∧ Y*H+Z=0 := by
  have det := (hr.mul hy).sub (hx.mul hs)
  have q := ((hx.mul hu).sub (hr.mul hz)).div det pivot
  have np := det.nonzero pivot
  have eq : (x*u-r*z)/(r*y-x*s)=d/A := by
    apply (div_eq_div_iff np na).mpr
    apply mul_right_cancel₀ na
    linear_combination x*e-r*f
  rw [eq] at q
  exact ⟨_,q,leading a na q hr hs hu e,leading a na q hx hy hz f⟩

end QSR.Integration.Ord.AxisField.Lower.First2x
