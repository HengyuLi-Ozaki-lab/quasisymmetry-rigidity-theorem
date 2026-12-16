import ProductAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]
variable {x y z r T W L J H N : K} {l j i G : ResidueField O}

theorem combine [CharZero F] (x y z r T W L J H η N : F) (nz : z ≠ 0) (nr : r ≠ 0) :
  2*z^2*(N*comb x y z r T W L J H η) =
    2*z^2*(N*((x-px z r-η*ax z T W L J)*facX x y z r T W L J H +
              (y-py z r-η*ay z T W L J)*facY x y z r T W L J H +
              r^3*facC x y z r T W L J H)) +
    N*(η*r)*(x/r*quaX x y z r T W L J H + y/r*quaY x y z r T W L J H + quaR x y z r T W L J H) := by
  unfold comb
  dsimp only
  rw [product0]
  have e := product1 x y z r T W L J H nz
  have dx : r*(x/r) = x := mul_div_cancel₀ _ nr
  have dy : r*(y/r) = y := mul_div_cancel₀ _ nr
  linear_combination N*η*e - N*η*quaX x y z r T W L J H*dx - N*η*quaY x y z r T W L J H*dy

theorem no_profile (co : ConstantsIn O) (rx : Reduces O x 0) (ry : Reduces O y 0)
    (rz : Reduces O z n) (rr : Reduces O r 0)
    (rt : Reduces O T t) (rw₀ : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j) (ri : Reduces O H i)
    (nn : n ≠ 0) (nt : t ≠ 0) (nr : r ≠ 0) (ne : η ≠ 0) (sm : Reduces O (η/r) 0)
    (xx : Reduces O (x/r) (-6*n)) (yy : Reduces O (y/r) (-12*n))
    (memb : comb x y z r T W L J H η / η^2 ∈ O)
    (pr : Profile O η r z x y T W L J n t w l j i) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨N,D,nd,sf,sa,sb,sc⟩ := pr
  have a := facX_read rx ry rz rr rt rw₀ rl rj ri
  have b := facY_read rx ry rz rr rt rw₀ rl rj ri
  have c := facC_read rx ry rz rr rt rw₀ rl rj ri
  have f := quaX_read rx ry rz rr rt rw₀ rl rj ri
  have g := quaY_read rx ry rz rr rt rw₀ rl rj ri
  have h := quaR_read rx ry rz rr rt rw₀ rl rj ri
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have t₀ := two.mul (rz.pow 2)
  have lhs := (t₀.mul (CubicI.prod sa sb sc a b c)).add
    (sf.mul (((xx.mul f).add (yy.mul g)).add h))
  rw [←combine x y z r T W L J H η N (rz.nonzero nn) nr,projected n t w l j i D nn] at lhs
  have z₀ := smulW1f sm (O.toSubring.mul_mem
    (O.toSubring.mul_mem (as_member t₀) (as_member sf)) memb)
  have eq : η/r*(2*z^2*(N*(η*r))*(comb x y z r T W L J H η/η^2)) =
      2*z^2*(N*comb x y z r T W L J H η) := by field_simp <;> ring
  rw [eq] at z₀
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nn)) nt) nd (lhs.unique z₀)

end QSR.Integration.Ord.AxisField.Lower.TestAL
