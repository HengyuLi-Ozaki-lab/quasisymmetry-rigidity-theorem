import Data114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

structure Slow114 (O : ValuationSubring K) (z : K) : Prop where
  mem : z ∈ intrinsic h
  ring : z ∈ O
  diff : δ z ∈ O

theorem slow_constant114 (co : ConstantsIn O) (c : ℂ) :
    Slow114 h O (algebraMap ℂ K c) :=
  ⟨(intrinsic h).algebraMap_mem c,co c, by rw [Derivation.map_algebraMap];exact O.zero_mem⟩

theorem slow_nat114 (co : ConstantsIn O) (n : ℕ) : Slow114 h O (n:K) := by
  simpa only [map_natCast] using slow_constant114 h co (n:ℂ)

theorem slow_frac114 (co : ConstantsIn O) (n m' : ℕ) : Slow114 h O ((n:K)/(m':K)) := by
  simpa only [map_div₀,map_natCast] using slow_constant114 h co ((n:ℂ)/(m':ℂ))

theorem slow_negfrac114 (co : ConstantsIn O) (n m' : ℕ) : Slow114 h O (-(n:K)/(m':K)) := by
  simpa only [map_div₀,map_natCast,map_neg] using slow_constant114 h co (-(n:ℂ)/(m':ℂ))

variable {h} {x y : K}

theorem Slow114.add (a : Slow114 h O x) (b : Slow114 h O y) :
    Slow114 h O (x+y) :=
  ⟨add_mem a.mem b.mem,O.add_mem _ _ a.ring b.ring,
    by rw [map_add];exact O.add_mem _ _ a.diff b.diff⟩

theorem Slow114.neg (a : Slow114 h O x) : Slow114 h O (-x) :=
  ⟨neg_mem a.mem,O.neg_mem _ a.ring,by rw [map_neg];exact O.neg_mem _ a.diff⟩

theorem Slow114.mul (a : Slow114 h O x) (b : Slow114 h O y) :
    Slow114 h O (x*y) :=
  ⟨mul_mem a.mem b.mem,O.toSubring.mul_mem a.ring b.ring, by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact O.add_mem _ _ (O.toSubring.mul_mem a.ring b.diff) (O.toSubring.mul_mem b.ring a.diff)⟩

theorem Slow114.pow (a : Slow114 h O x) (n : ℕ) :
    Slow114 h O (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨one_mem _,O.one_mem,by rw [Derivation.map_one_eq_zero];exact O.zero_mem⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul a


end QSR.Integration.Ord.AxisField.Lower

