import Assembly45

/-! Scale the measured radial derivative by (Dk)⁻³. The derivatives
in the second pair of factors are the scaled unnormalized derivatives.
The homogenized expression is polynomial over every commutative ring. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] axisModule subModuleSelf subModuleBase

noncomputable def fastRhs {F : Type} [Field F] (k j dj a b ε U V : F) : F :=
  let X := 4*k/a - 4*k^2*j*ε
  let Y := ε*(2*k^4*(dj/a+b/a+j^2)-2)
  let DX := 4/a + 4*k*U/a - 8*k*j*ε - 4*k^2*dj*ε^2
  let DY := 8*k^3*ε*(dj/a+b/a+j^2) + 2*k^4*(V/a+2*j*dj*ε^2)
  2*(X*DX+Y*DY)

noncomputable def fastPoly {F : Type} [CommRing F] (k j dj ia b ε e U V : F) : F :=
  let X := 4*k*ia - 4*k^2*j*ε
  let Y := ε*(2*k^4*(dj*ia+b*ia+j^2)-2)
  let DX := 4*e*ia + 4*k*U*ia - 8*k*j*ε*e - 4*k^2*dj*ε^2*e
  let DY := 8*k^3*ε*e*(dj*ia+b*ia+j^2) + 2*k^4*(V*ia+2*j*dj*ε^2*e)
  2*(X*DX+Y*DY)

theorem fast_scale {F : Type} [Field F] (k j dj a b ε e U V : F) :
    fastPoly k j dj a⁻¹ b ε e (e*U) (e*V) = e*fastRhs k j dj a b ε U V := by
  simp only [fastPoly,fastRhs,div_eq_mul_inv]
  ring

theorem fast_center {F : Type} [CommRing F] (ia b e U V : F) :
    fastPoly 1 0 0 ia b 0 e U V = 32*ia^2*(e+U) := by
  unfold fastPoly
  ring

theorem fast_equation {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}
    {k j a b : F} (f : Fiber d k j) (nDk : d k ≠ 0)
    (ia : d a⁻¹ = 0) (db : d b = 0)
    (hx : f.x = (4*k/a)*d k + (-4*k^2*j))
    (hy : f.y = (2*k^4/a)*d j + (2*k^4*(b/a+j^2)-2)) :
    let ε := (d k)⁻¹
    f.s / (d k)^3 = fastRhs k j (d j) a b ε (ε^2*d (d k)) (ε^2*d (d j)) := by
  intro ε
  have two : d 2 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (2:ℂ)
  have four : d 4 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (4:ℂ)
  have radial : f.s = 2*(f.x*d f.x+f.y*d f.y) := by
    simp only [Fiber.s,Fiber.N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    ring
  have inv : ε*d k = 1 := inv_mul_cancel₀ nDk
  have x : ε*f.x = 4*k/a-4*k^2*j*ε := by
    rw [hx,mul_add,← mul_assoc,mul_comm ε (4*k/a),mul_assoc,inv]
    ring
  have y : ε*f.y = ε*(2*k^4*(d j/a+b/a+j^2)-2) := by
    rw [hy]
    ring
  have dx : ε^2*d f.x =
      4/a+4*k*(ε^2*d (d k))/a-8*k*j*ε-4*k^2*d j*ε^2 := by
    rw [hx]
    simp only [div_eq_mul_inv,Derivation.map_add,Derivation.leibniz,Derivation.leibniz_pow,
      nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,
      map_neg,four,ia,mul_zero,add_zero,zero_add]
    linear_combination (4*a⁻¹*(ε*d k+1) - 8*k*j*ε)*inv
  have dy : ε^2*d f.y =
      8*k^3*ε*(d j/a+b/a+j^2)+2*k^4*((ε^2*d (d j))/a+2*j*d j*ε^2) := by
    rw [hy]
    simp only [div_eq_mul_inv,Derivation.map_add,map_sub,Derivation.leibniz,
      Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,
      show 4-1=3 from rfl,pow_one,two,ia,db,mul_zero,add_zero,zero_add,sub_zero]
    linear_combination (8*k^3*ε*(d j*a⁻¹+b*a⁻¹+j^2))*inv
  rw [radial,fastRhs,← x,← y,← dx,← dy]
  simp only [ε,div_eq_mul_inv,← inv_pow]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem fast_radial (nDk : δ (k h) ≠ 0) (mf : MeasuredFiber h f) :
    let ε := (δ (k h))⁻¹
    f.s / (δ (k h))^3 =
      fastRhs (k h) (j h) (δ (j h)) (fr h r).a (fr h r).b ε
        (ε^2 * δ (δ (k h))) (ε^2 * δ (δ (j h))) := by
  have ia : δ (fr h r).a⁻¹ = 0 := by
    have z := δ.map_algebraMap ((m.a:ℂ)⁻¹)
    rw [map_inv₀] at z
    exact z
  have db : δ (fr h r).b = 0 := δ.map_algebraMap (m.b:ℂ)
  obtain ⟨hx,hy⟩ := measured_xy h r f mf
  exact fast_equation f nDk ia db hx hy

end QSR.Integration.Ord.AxisField.Third
