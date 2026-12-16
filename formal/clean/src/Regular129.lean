import Assembly128
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

/-- Integrality of a representative and its scaled derivative at the same pole. -/
structure Regular129 (O : ValuationSubring K) (ρ G x : K) : Prop where
  mem : x ∈ intrinsic h
  ring : x ∈ O
  diff : ρ*δ x/G ∈ O

variable {h} {ρ G x y : K}

theorem Regular129.add (p : Regular129 h O ρ G x) (q : Regular129 h O ρ G y) :
    Regular129 h O ρ G (x+y) := by
  refine ⟨add_mem p.mem q.mem,O.add_mem _ _ p.ring q.ring,?_⟩
  rw [map_add,mul_add,add_div]
  exact O.add_mem _ _ p.diff q.diff

theorem Regular129.mul (p : Regular129 h O ρ G x) (q : Regular129 h O ρ G y) :
    Regular129 h O ρ G (x*y) := by
  refine ⟨mul_mem p.mem q.mem,O.mul_mem _ _ p.ring q.ring,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,add_div,
    mul_left_comm ρ x,mul_left_comm ρ y,mul_div_assoc x,mul_div_assoc y]
  exact O.add_mem _ _ (O.mul_mem _ _ p.ring q.diff) (O.mul_mem _ _ q.ring p.diff)

theorem Regular129.neg (p : Regular129 h O ρ G x) :
    Regular129 h O ρ G (-x) := by
  refine ⟨neg_mem p.mem,O.neg_mem _ p.ring,?_⟩
  rw [map_neg,mul_neg,neg_div]
  exact O.neg_mem _ p.diff

theorem Slow114.regular129 (s : Slow114 h O x) (m : ρ/G ∈ O) :
    Regular129 h O ρ G x := by
  refine ⟨s.mem,s.ring,?_⟩
  rw [← div_mul_eq_mul_div]
  exact O.mul_mem _ _ m s.diff

theorem Flow124.regular129 {a b : ResidueField O} (p : Flow124 h O ρ G x a b) :
    Regular129 h O ρ G x :=
  ⟨p.mem,as_member p.red,as_member p.der⟩

end QSR.Integration.Ord.AxisField.Lower
