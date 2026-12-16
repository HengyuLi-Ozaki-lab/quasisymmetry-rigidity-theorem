import DefsTP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
open QSR.Target QSR.LocalJet Third CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]

structure Constraint1 (M H L R F2 A0 A2 N J : E) : Prop where
  rowH : -37312*A2 + 9328*F2 - 1166*H + 138432*J + 583*L^2 - 2332*L*R - 97862*L + 2332*R^2 + 12528*R = 0
  rowG : -30584571776*A0*M - 30584571776*A2*M - 262303360*H*J + 327879200*H*L + 15292285888*H*M - 4915955520*J^2 + 7065448320*J*L + 3584129505*L^2*M - 3008727520*L^2 - 14336518020*L*M*R - 10930895536*L*M + 14336518020*M*R^2 - 8722780704*M*R + 115351510768*M - 131151680*N = 0
  rowF : -99436170*J^2 + 44848220*J*L - 29800045*L*M + 59600090*M*R + 179746692*M = 0

theorem bridge1 {a b l K0 r m0 m2 n t f2 : E} (na : a ≠ 0)
    (h : polyH1 a b l K0 r m2 f2 t = 0)
    (g : polyG1 a b l K0 r m0 m2 n t = 0)
    (f : polyF1 a b l r t = 0) :
    Constraint1 (a*b^3) (b*K0) (b*l) (b*r/a) (b*f2/a) m0 (b*m2/a) (b^2*n) (b*t) := by
  have inv := mul_inv_cancel₀ na
  refine ⟨?_,?_,?_⟩
  · delta polyH1 at h
    simp only [div_eq_mul_inv]
    linear_combination a⁻¹^2*b * h +
      (1166*K0*a*a⁻¹*b + 1166*K0*b - 583*a*a⁻¹*b^2*l^2 + 97862*a*a⁻¹*b*l - 138432*a*a⁻¹*b*t + 2332*a⁻¹*b^2*l*r - 9328*a⁻¹*b*f2 + 37312*a⁻¹*b*m2 - 12528*a⁻¹*b*r - 583*b^2*l^2 + 97862*b*l - 138432*b*t) * inv
  · delta polyG1 at g
    simp only [div_eq_mul_inv]
    linear_combination a⁻¹*b^2 * g +
      (-15292285888*K0*a*b^4 - 327879200*K0*b^2*l + 262303360*K0*b^2*t - 3584129505*a*b^5*l^2 + 10930895536*a*b^4*l + 30584571776*a*b^3*m0 - 115351510768*a*b^3 + 14336518020*a⁻¹*b^5*r^2 + 3008727520*b^2*l^2 - 7065448320*b^2*l*t + 131151680*b^2*n + 4915955520*b^2*t^2) * inv
  · delta polyF1 at f
    simp only [div_eq_mul_inv]
    linear_combination b^2 * f +
      (59600090*b^4*r) * inv

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}

theorem ofGF1 (φ : ℝ →+* E) {e : ℝ} (gf : GF1 m r e) :
    Constraint1 (φ m.a * (φ m.b)^3) (φ m.b * φ r.K₀) (φ m.b * φ m.lam)
      (φ (m.b * r.p₂ 2 / m.a)) (φ m.b * φ (r.f₃ 2) / φ m.a) (φ (r.m₂ 0))
      (φ m.b * φ (r.m₂ 2) / φ m.a) ((φ m.b)^2 * φ r.n₂) (φ m.b * φ e) := by
  delta GF1 at gf
  delta polyH1 polyG1 polyF1 at gf
  have na := (map_ne_zero φ).mpr m.a_ne
  rw [map_div₀,map_mul]
  apply bridge1 na
  · have eq := congrArg φ gf.1
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq
  · have eq := congrArg φ gf.2.1
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq
  · have eq := congrArg φ gf.2.2
    simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat,map_zero] at eq
    exact eq

end QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
