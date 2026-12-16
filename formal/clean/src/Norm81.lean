import Assembly80
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
 {η : K}

/-- Horizontal coordinates with the common curvature factor kept outside all derivatives. -/
noncomputable def hor81 (n : ℕ) := 2*realInclusion m.a*(k h)⁻¹^3*δ^[n+1] (k h)

noncomputable def ver81 (n : ℕ) := realInclusion m.a*δ^[n+1] (j h)

theorem norm81 (co : ConstantsIn O) (nx : X h ≠ 0)
    {b s p d f : ResidueField O} (nb : b ≠ 0)
    (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b)
    (hd : Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d)
    (hf : Reduces O ((X h)⁻¹*η^2*((k h)⁻¹*δ^[3] (k h))) f)
    (hz : Reduces O ((X h)⁻¹*η^3*((k h)⁻¹*δ^[4] (k h))) (d*f))
    (hk5 : Reduces O ((X h)⁻¹*η^4*((k h)⁻¹*δ^[5] (k h))) (f^2))
    (hp : Reduces O (η*δ (δ (W h))) p)
    (hq : Reduces O (η^2*δ (δ (δ (W h)))) (s*f))
    (ht : Reduces O (η^3*δ (δ (δ (δ (W h))))) (p*f))
    (hw5 : Reduces O (η^4*δ^[5] (W h)) (s*f^2)) :
    let x := 2*putConstant co (m.a:ℂ)/b
    Reduces O (hor81 h 0) x ∧
    Reduces O (η*hor81 h 1) (x*d) ∧
    Reduces O (η^2*hor81 h 2) (x*f) ∧
    Reduces O (η^3*hor81 h 3) (x*(d*f)) ∧
    Reduces O (η^4*hor81 h 4) (x*f^2) ∧
    Reduces O (η*ver81 h 1) p ∧
    Reduces O (η^2*ver81 h 2) (s*f) ∧
    Reduces O (η^3*ver81 h 3) (p*f) ∧
    Reduces O (η^4*ver81 h 4) (s*f^2) := by
  intro x
  have ra : Reduces O (2*realInclusion m.a) (2*putConstant co (m.a:ℂ)) := by
    have q := co.specialize (2*(m.a:ℂ))
    rw [map_mul,map_ofNat,map_mul,map_ofNat] at q
    exact q
  have rx : Reduces O (2*realInclusion m.a*(k h)⁻¹^2*X h) x := by
    have q := ra.mul (hb.inv nb)
    rw [inv_div,div_inv_eq_mul,← mul_assoc,← div_eq_mul_inv] at q
    exact q
  have first : Reduces O (hor81 h 0) x := by
    convert rx using 1
    rw [hor81,show 0+1=1 from rfl,Function.iterate_one,X,div_eq_mul_inv]
    ring
  have hor (n : ℕ) {u : K} {v : ResidueField O}
      (p : Reduces O ((X h)⁻¹*u*((k h)⁻¹*δ^[n+1] (k h))) v) :
      Reduces O (u*hor81 h n) (x*v) := by
    have q := rx.mul p
    rw [mul_assoc _ (X h),← mul_assoc (X h),← mul_assoc (X h),mul_inv_cancel₀ nx,one_mul] at q
    convert q using 1
    unfold hor81
    ring
  have ver (n : ℕ) : ver81 h n = δ^[n+1] (W h) := scaled_rates68 h (n+1)
  rw [ver,ver,ver,ver]
  exact ⟨first,hor 1 hd,hor 2 hf,hor 3 hz,hor 4 hk5,hp,hq,ht,hw5⟩

end QSR.Integration.Ord.AxisField.Lower

