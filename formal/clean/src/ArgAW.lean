import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChainAW
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV


def Change (O : ValuationSubring K) (η x x' : K) (w : ResidueField O) : Prop :=
  Reduces O ((η*δ x - x')/η) w

structure arg (O : ValuationSubring K) (η x : K) (a : ResidueField O)
    (d : K) (b : ResidueField O) : Prop where
  val : Reduces O x a
  rate : Change O η x d b

variable {x y d l k₁ : K} {a r b c : ResidueField O}

theorem arg.add (p : arg O η x a d b) (q : arg O η y r l c) :
    arg O η (x+y) (a+r) (d+l) (b+c) := by
  refine ⟨p.val.add q.val,?_⟩
  unfold Change
  have u : (η*δ (x+y)-(d+l))/η = (η*δ x-d)/η+(η*δ y-l)/η := by
    rw [map_add];ring
  rw [u]
  exact Reduces.add p.rate q.rate

theorem arg.neg (p : arg O η x a d b) :
    arg O η (-x) (-a) (-d) (-b) := by
  refine ⟨p.val.neg,?_⟩
  unfold Change
  rw [map_neg,show (η* -δ x - -d)/η = -((η*δ x-d)/η) by ring]
  exact Reduces.neg p.rate

theorem arg.times (p : arg O η x a d b) (q : arg O η y r l c) :
    arg O η (x*y) (a*r) (x*l+y*d) (a*c+r*b) := by
  refine ⟨p.val.mul q.val,?_⟩
  unfold Change
  have u : (η*δ (x*y)-(x*l+y*d))/η = x*((η*δ y-l)/η)+y*((η*δ x-d)/η) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring
  rw [u]
  exact (p.val.mul q.rate).add (q.val.mul p.rate)

theorem arg.num (j : ℕ) (p : arg O η x a d b) :
    arg O η ((j:K)*x) (j*a) (j*d) (j*b) := by
  have v := CubicI.num O j
  refine ⟨v.mul p.val,?_⟩
  unfold Change
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,δ.map_natCast,mul_zero,add_zero,
    mul_left_comm,←mul_sub,mul_div_assoc]
  exact v.mul p.rate

theorem arg.inverse (p : arg O η x a (k₁*x) b) (na : a ≠ 0) :
    arg O η x⁻¹ a⁻¹ (-k₁*x⁻¹) (-(a⁻¹^2*b)) := by
  have ri := p.val.inv na
  have nx := p.val.nonzero na
  refine ⟨ri,?_⟩
  unfold Change
  have u : (η*δ x⁻¹- -k₁*x⁻¹)/η = -(x⁻¹^2*((η*δ x-k₁*x)/η)) := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    simp only [div_eq_mul_inv]
    linear_combination -(k₁*x⁻¹*η⁻¹)*(mul_inv_cancel₀ nx)
  rw [u]
  exact ((ri.pow 2).mul p.rate).neg

theorem Change.unscale (j : ℕ) (nz : (j : ResidueField O) ≠ 0)
    (p : Change O η ((j:K)*x) (j*d) (j*b)) :
    Reduces O ((η*δ x-d)/η) b := by
  have nj := (CubicI.num O j).nonzero nz
  unfold Change at p
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,δ.map_natCast,mul_zero,add_zero,
    mul_left_comm,←mul_sub,mul_div_assoc] at p
  have q := p.div (CubicI.num O j) nz
  rwa [mul_div_cancel_left₀ _ nj,mul_div_cancel_left₀ _ nz] at q

end QSR.Integration.Ord.AxisField.Lower.ChainAW
