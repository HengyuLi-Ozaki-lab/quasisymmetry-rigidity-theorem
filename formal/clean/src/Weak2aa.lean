import Symbol2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


def Weak (O : ValuationSubring K) (η x : K) := x/η ∈ O
variable {u v x y : K}

theorem Weak.add (a : Weak O η x) (b : Weak O η y) : Weak O η (x+y) := by
  unfold Weak
  rw [add_div]
  exact O.toSubring.add_mem a b

theorem Weak.sub (a : Weak O η x) (b : Weak O η y) : Weak O η (x-y) := by
  unfold Weak
  rw [sub_div]
  exact O.toSubring.sub_mem a b

theorem Weak.mul (a : Weak O η x) (b : y ∈ O) : Weak O η (y*x) := by
  unfold Weak
  rw [mul_div_assoc]
  exact O.toSubring.mul_mem b a

theorem Weak.cancel (a : Weak O η (y*x)) (ny : y ≠ 0) (iy : y⁻¹ ∈ O) :
    Weak O η x := by
  have l := a.mul iy
  rwa [←mul_assoc,inv_mul_cancel₀ ny,one_mul] at l

theorem Weak.cancelNat (co : ConstantsIn O) (n : ℕ) [NeZero n]
    (a : Weak O η ((n:K)*x)) : Weak O η x := by
  refine a.cancel (Nat.cast_ne_zero.mpr (NeZero.ne _)) ?_
  simpa only [map_inv₀,map_natCast] using co ((n:ℂ)⁻¹)

theorem Weak.diff (g : Tangent69 h O η) (mx : x ∈ intrinsic h) (a : Weak O η x) :
    Weak O η (η*δ x) := by
  have scale : η⁻¹*x ∈ O := by rw [←div_eq_inv_mul]; exact a
  have jet := mult_jet70 h g mx scale 1
  rw [pow_one,inv_mul_cancel₀ g.ne,one_mul] at jet
  unfold Weak
  rw [mul_div_cancel_left₀ _ g.ne]
  exact jet

theorem Weak.force {σ : ℕ → K} {f : Form65} (ne : η≠0) (r : Side138 O σ)
    (a : Tiny134 O η (x+η*f.eval σ)) : Weak O η x := by
  have light : f.eval σ ∈ O := by
    clear a
    induction f with
    | atom i => exact r.mem i
    | lit n => exact intCast_mem O.toSubring n
    | add u v a b => exact O.toSubring.add_mem a b
    | mul u v a b => exact O.toSubring.mul_mem a b
  unfold Tiny134 at a
  rw [add_div,mul_div_cancel_left₀ _ ne] at a
  have l := O.toSubring.sub_mem (as_member a) light
  rwa [add_sub_cancel_right] at l

theorem derivative (η p n e : K) (de : η*δ e=(2-n)*e) :
    η*δ (eqM2g p n e (η*δ n)) =
      md p n e (η*δ p) (η*δ n) (η*δ (η*δ n)) := by
  have four : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have eight : δ (8:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (8:ℂ)
  simp only [eqM2g,md,sq,map_sub,map_add,Derivation.leibniz,smul_eq_mul,four,eight]
  linear_combination -p * de

end QSR.Integration.Ord.AxisField.Lower.Force2aa
