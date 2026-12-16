import IndicialW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

variable {w x y : K}

def Near0f (O : ValuationSubring K) (w x : K) : Prop :=
  x ∈ O ∧ ∃ c : ℂ, algebraMap ℂ K c ∈ O ∧ w*(x-algebraMap ℂ K c) ∈ O

theorem Near0f.cst (co : ConstantsIn O) (w : K) (c : ℂ) :
    Near0f O w (algebraMap ℂ K c) :=
  ⟨co _,c,co _,by rw [sub_self,mul_zero];exact O.zero_mem⟩

theorem Near0f.nat (co : ConstantsIn O) (w : K) (n : ℕ) :
    Near0f O w (n:K) := by
  simpa only [map_natCast] using Near0f.cst co w (n:ℂ)

theorem Near0f.add (a : Near0f O w x) (b : Near0f O w y) :
    Near0f O w (x+y) := by
  obtain ⟨hx,c,hc,u⟩ := a
  obtain ⟨hy,d,hd,v⟩ := b
  refine ⟨O.add_mem _ _ hx hy,c+d,by rw [map_add];exact O.add_mem _ _ hc hd,?_⟩
  rw [map_add]
  convert O.add_mem _ _ u v using 1
  ring

theorem Near0f.neg (a : Near0f O w x) : Near0f O w (-x) := by
  obtain ⟨hx,c,hc,u⟩ := a
  refine ⟨O.toSubring.neg_mem hx,-c,by rw [map_neg];exact O.toSubring.neg_mem hc,?_⟩
  rw [map_neg]
  convert O.toSubring.neg_mem u using 1
  ring

theorem Near0f.sub (a : Near0f O w x) (b : Near0f O w y) :
    Near0f O w (x-y) := by rw [sub_eq_add_neg];exact a.add b.neg

theorem Near0f.mul (a : Near0f O w x) (b : Near0f O w y) :
    Near0f O w (x*y) := by
  obtain ⟨hx,c,hc,u⟩ := a
  obtain ⟨hy,d,hd,v⟩ := b
  refine ⟨O.mul_mem _ _ hx hy,c*d,by rw [map_mul];exact O.mul_mem _ _ hc hd,?_⟩
  rw [map_mul]
  convert O.add_mem _ _ (O.mul_mem _ _ u hy) (O.mul_mem _ _ hc v) using 1
  ring

theorem Near0f.pow (a : Near0f O w x) (m : ℕ) : Near0f O w (x^m) := by
  induction m with
  | zero => exact ⟨by rw [pow_zero];exact O.one_mem,1,by rw [map_one];exact O.one_mem,by rw [pow_zero,map_one,sub_self,mul_zero];exact O.zero_mem⟩
  | succ m ih => rw [pow_succ];exact ih.mul a

theorem Near0f.t (nw : w ≠ 0) (sw : Reduces O w⁻¹ 0) (m : x ∈ O) :
    Near0f O w (x*w⁻¹) := by
  refine ⟨O.mul_mem _ _ m (as_member sw),0,by rw [map_zero];exact O.zero_mem,?_⟩
  rwa [map_zero,sub_zero,mul_left_comm,mul_inv_cancel₀ nw,mul_one]

theorem Near0f.zero (co : ConstantsIn O) (nw : w ≠ 0) (sw : Reduces O w⁻¹ 0)
    (a : Near0f O w x) (z : Reduces O x 0) : w*x ∈ O := by
  obtain ⟨_,c,_,u⟩ := a
  have p := (Reduces.self (⟨_,u⟩ : O)).mul sw
  change Reduces O (w*(x-algebraMap ℂ K c)*w⁻¹) (_*0) at p
  rw [mul_zero,mul_comm w,mul_assoc,mul_inv_cancel₀ nw,mul_one] at p
  have n := p.unique (z.sub (co.specialize c))
  rw [zero_sub,eq_comm,neg_eq_zero] at n
  have n : c = 0 := (putConstant co).injective (by rw [n,map_zero])
  rwa [n,map_zero,sub_zero] at u

end QSR.Integration.Ord.AxisField.Lower

