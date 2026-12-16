import JetW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {μ t d x : K} {a b c s v z : ℂ}
variable {X l : ResidueField O} {n : ℕ} {g : Gauge0g O t d}

theorem Jet0g.next (p : Jet0g g n x a b c X)
    (clock : Clock0b h O μ (-1)) (mt : t ∈ intrinsic h)
    (rt : Reduces O (μ/t) (-1)) (md : d ∈ intrinsic h) (mx : x ∈ intrinsic h)
    (rate : Reduces O (t*δ d/d) l) (pt : Jet0g g 0 (δ t) 1 v z 0) :
    Jet0g g (n+1) (δ x) (-n*a) ((1-n)*b-v*n*a)
      ((2-n)*c+v*(1-n)*b-z*n*a) ((l-n)*X) := by
  let e := (x*t^n-(algebraMap ℂ K a + algebraMap ℂ K b*t + algebraMap ℂ K c*t^2))/d
  have re : Reduces O e X := p
  have me : e ∈ intrinsic h := div_mem (sub_mem (mul_mem mx (pow_mem mt n))
    (add_mem (add_mem ((intrinsic h).algebraMap_mem a)
      (mul_mem ((intrinsic h).algebraMap_mem b) mt))
      (mul_mem ((intrinsic h).algebraMap_mem c) (pow_mem mt 2)))) md
  have de : Reduces O (t*δ e) 0 := by
    have r := (clock.still _ me (as_member re)).div rt (neg_ne_zero.mpr one_ne_zero)
    rw [zero_div] at r
    convert r using 1
    field_simp [clock.ne,g.nt]
    ring
  have eq : x*t^n=algebraMap ℂ K a + algebraMap ℂ K b*t + algebraMap ℂ K c*t^2 + d*e := by
    dsimp only [e]
    rw [mul_div_cancel₀ _ g.nd,add_sub_cancel]
  have dex := congrArg δ eq
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_algebraMap,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,zero_add,mul_zero,add_zero,
    show 2-1=1 from rfl,pow_one] at dex
  have dx : δ x*t^(n+1) = (algebraMap ℂ K b*t+2*algebraMap ℂ K c*t^2-n*(x*t^n))*δ t+
      d*(t*δ e + t*δ d/d*e) := by
    rw [mul_add d,mul_left_comm d (t*δ d/d),mul_div_cancel₀ _ g.nd]
    cases n with
    | zero => simp only [Nat.cast_zero,zero_mul] at dex ⊢; linear_combination t * dex
    | succ j =>
      rw [Nat.succ_sub_one] at dex
      simp only [pow_succ]
      linear_combination t * dex
  have r : Jet0g g 0 (algebraMap ℂ K b*t+2*algebraMap ℂ K c*t^2-n*(x*t^n))
      (-n*a) ((1-n)*b) ((2-n)*c) (-n*X) := by
    unfold Jet0g at *
    have nat : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
    convert nat.neg.mul p using 1
    simp only [pow_zero,mul_one,map_sub,map_add,map_pow,map_neg,map_mul,map_natCast,
      map_one,map_ofNat]
    ring
  have rv := r.mul pt
  unfold Jet0g at rv ⊢
  have out := rv.add (de.add (rate.mul re))
  rw [dx]
  convert out using 1
  · simp only [pow_zero,mul_one,map_mul,map_add,map_sub,map_neg,map_one,map_natCast,map_ofNat]
    field_simp [g.nd]
    ring
  · rw [map_one];ring

end QSR.Integration.Ord.AxisField.Lower
