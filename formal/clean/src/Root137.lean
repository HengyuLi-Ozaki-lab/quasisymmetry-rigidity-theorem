import Assembly135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


theorem root137 {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) {O : ValuationSubring K} {η ρ g : K} {d r : ResidueField O}
    (co : ConstantsIn O) (tan : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (mg : g ∈ intrinsic h) (rg : Reduces O g r)
    (nr : r ≠ 0) (dg : Reduces O (ρ * δ g) (r*(1+r/2)))
    (eq : r*(r+2)*(11*r^2+88*r-316)=0) : r = -2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_contra bad
  have n2 : r+2≠0 := by intro t;apply bad;linear_combination t
  have quad := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero nr n2)
  have n4 : r+4 ≠ 0 := by
    intro t
    have rr : r = -4 := by linear_combination t
    rw [rr] at quad
    norm_num at quad
  have nρ : ρ ≠ 0 := by
    intro ht
    rw [ht,div_zero] at scale
    exact nd (scale.unique (Reduces.zero O))
  have jet : Pair74 h O η 1 r (d*(r*(1+r/2))) := by
    refine ⟨g,mg,by rw [one_mul];exact rg,?_⟩
    have der := scale.mul dg
    rw [← mul_assoc,div_mul_cancel₀ _ nρ] at der
    rw [one_mul]
    exact der
  have neg : Pair74 h O η 1 (-316) 0 := by
    simpa only [map_neg,map_ofNat] using Pair74.cst (h:=h) (η:=η) co (-316:ℂ)
  have obs := (((jet.times jet).num 11).add (jet.num 88)).add neg
  simp only [Nat.cast_ofNat] at obs
  have dobs := obs.zero tan (by linear_combination quad)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (show (11:ResidueField O)≠0 by norm_num) n4) nd) nr) n2
  linear_combination dobs


end QSR.Integration.Ord.AxisField.Lower

