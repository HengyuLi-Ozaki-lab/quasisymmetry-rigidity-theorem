import Slots131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private theorem evalLit131 (σ : ℕ → K) (n : ℤ) : Form65.eval σ (.lit n) = (n:K) := rfl
private theorem evalAtom131 (σ : ℕ → K) (j : ℕ) : Form65.eval σ (.atom j) = σ j := rfl
private theorem evalAdd131 (σ : ℕ → K) (x y : Form65) :
    Form65.eval σ (.add x y) = x.eval σ + y.eval σ := rfl
private theorem evalMul131 (σ : ℕ → K) (x y : Form65) :
    Form65.eval σ (.mul x y) = x.eval σ * y.eval σ := rfl

private theorem drive_spec131 (I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l ρ E C Z J : K)
    (di : δ I = 0) (da : δ a = 0) (db : δ b = 0) (dl : δ lam = 0)
    (d5 : δ p₅ = 0) (d6 : δ p₆ = 0) (d7 : δ p₇ = 0) (d8 : δ p₈ = 0)
    (zz : A*d*Z=1) (jj : J=a^2*z*g*d) (dr : ρ=2*a*A*d*z*g^2)
    (ee : E=z*g^2) (cc : C=1+J/Z+4*a*w/Z)
    (dA : ρ*δ A= -A*E*C) (dd : ρ*δ d=d*(E*C-1))
    (dw : ρ*δ w=ρ*(A*(-I*(Z-J)/2)+a^2*A^2-a*b-w^2))
    (dg : ρ*δ g=g*(1-g*(v+x)+E*C)) (dx : ρ*δ x=u-E*x*C)
    (dz : ρ*δ z=z*(g*(v+2*x)-2*E*C))
    (dv : ρ*δ v=f+g*v*(x-v)-E*C*v) (du : ρ*δ u=l+(1-g*v-E*C)*u) :
    let σ := slots131 I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l
    ∀ j : ℕ, j < 16 → ρ*δ (σ j)=(drive131 j).eval σ := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ad : A*d=Z⁻¹ := (eq_inv_of_mul_eq_one_left zz)
  have form : C=1+a^2*z*g*d*(A*d)+4*a*w*(A*d) := by
    rw [cc,jj,ad,div_eq_mul_inv,div_eq_mul_inv]
  intro σ j hj
  unfold σ
  interval_cases j <;>
    simp (config := {decide := true}) only [drive131,↓reduceIte,evalLit131,evalAtom131,evalAdd131,evalMul131,
      slots131,Int.cast_neg,Int.cast_ofNat,Int.cast_zero,Int.cast_one,
      di,da,db,dl,d5,d6,d7,d8,mul_zero,dg,dA,dd,dw,dx,dz,dv,du,ee,form,jj]
  · ring
  · ring
  · ring
  · rw [dr]
    linear_combination -(a*A*z*g^2*I)*zz
  · ring
  · ring
  · ring
  · ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- The formal derivative table coincides with the moving clock on the
original field, through all slots that are differentiated. -/
theorem actual_drive131 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    ∀ j : ℕ, j < 16 → ρ*δ (σ j)=(drive131 j).eval σ := by
  intro a A Z J ρ E T V U F L G σ
  obtain ⟨_,jj,dr,_⟩ := chart130 h r chart
  obtain ⟨cc,dA,dd,dw⟩ := field130 h r chart
  obtain ⟨ng,dg,dx,dz,dv,du⟩ := rates130 h r chart
  obtain ⟨_,_,_,_,_,_,_,_,_,_,nz,_⟩ := chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have zz : A*(1/(A*Z))*Z=1 := by
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ (mul_ne_zero nA nz)
  have ee : E=E/G^2*G^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 ng)).symm
  have c (a : ℂ) := Derivation.map_algebraMap δ a
  exact drive_spec131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
    (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    ρ E (2*ρ*X h/E) Z J (c i) (c m.a) (c m.b) (c m.lam) (c r.K₀) (c (r.p₂ 0))
    (c (r.p₂ 1)) (c (r.p₂ 2)) zz jj dr ee cc dA dd dw dg dx dz dv du

end QSR.Integration.Ord.AxisField.Lower
