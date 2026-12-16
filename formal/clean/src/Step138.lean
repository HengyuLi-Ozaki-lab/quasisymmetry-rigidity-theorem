import Forms138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {O : ValuationSubring K} {s ρ η x y r t : K} {d : ResidueField O}

structure Step138 (h : Ready u m) (O : ValuationSubring K) (s ρ x y : K) : Prop where
  mi : x ∈ intrinsic h
  eq : Tiny134 O s (ρ * δ x - y)

theorem Step138.add (a : Step138 h O s ρ x y) (b : Step138 h O s ρ r t) :
    Step138 h O s ρ (x+r) (y+t) := by
  refine ⟨add_mem a.mi b.mi,?_⟩
  rw [map_add,mul_add,add_sub_add_comm]
  exact a.eq.add b.eq

theorem Step138.num (a : Step138 h O s ρ x y) (n : ℤ) :
    Step138 h O s ρ ((n:K)*x) ((n:K)*y) := by
  refine ⟨mul_mem (intCast_mem (intrinsic h) n) a.mi,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_intCast,mul_zero,
    add_zero,mul_left_comm,← mul_sub]
  exact a.eq.mul (intCast_mem O.toSubring n)

theorem Step138.next (a : Step138 h O s ρ x y) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (small : Tiny134 O s x) : Tiny134 O s y := by
  have aux := (small.rate tan nd scale a.mi).sub a.eq
  rwa [sub_sub_cancel] at aux

theorem Tiny134.num (p : Tiny134 O s x) (n : ℤ) : Tiny134 O s ((n:K)*x) :=
  p.mul (intCast_mem O.toSubring n)

theorem Tiny134.unit138 (co : ConstantsIn O) (n : ℤ) (hn : n≠0)
    (p : Tiny134 O s ((n:K)*x)) : Tiny134 O s x := by
  letI : CharZero (ResidueField O) := co.characteristic
  exact p.cancel (coef136 co n) (Int.cast_ne_zero.mpr hn)

end QSR.Integration.Ord.AxisField.Lower
