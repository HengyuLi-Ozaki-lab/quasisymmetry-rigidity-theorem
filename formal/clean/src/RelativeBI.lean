import NearBF
import LayersBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open CutBB
variable {O : ValuationSubring K} {θ ρ C x y u v : K} {σ τ : ℕ → K}
variable {n j i a b : ℕ} {p q : Raw}

theorem Window.norm (c : Window O σ τ C ρ θ) (i : ℕ) (hi : i < 36) :
    Near O θ (σ i/ρ^wt i) (τ i/ρ^wt i) := by
  have h := (c.val i hi).mul (Near.same (O.pow_mem c.ic (point i)))
  rwa [mul_comm (C^point i),←div_div,←div_div,div_mul_cancel₀ _ (pow_ne_zero _ c.nc),
    div_mul_cancel₀ _ (pow_ne_zero _ c.nc)] at h

theorem Window.first (c : Window O σ τ C ρ θ) : At O σ ρ :=
  ⟨c.nr,c.sr,c.sq,fun i hi => (c.norm i hi).left⟩

theorem Window.last (c : Window O σ τ C ρ θ) : At O τ ρ :=
  ⟨c.nr,c.sr,c.sq',fun i hi => (c.norm i hi).right⟩

theorem Window.monoNorm (c : Window O σ τ C ρ θ) (m : ℕ) :
    (Pack.value σ m-Pack.value τ m)/(θ*ρ^cost m)∈O := by
  have t := ((c.mono m).mul (Near.same (O.pow_mem c.ic (cost63 point m 36)))).diff
  rw [mul_comm (C^cost63 point m 36),←div_div,←div_div,div_mul_cancel₀ _ (pow_ne_zero _ c.nc),
    div_mul_cancel₀ _ (pow_ne_zero _ c.nc),←sub_div,div_div,mul_comm,←cost_eq] at t
  exact t

theorem Window.piece (c : Window O σ τ C ρ θ) (j : ℕ) (p : Raw) :
    ((shell j p).meaning σ-(shell j p).meaning τ)/(θ*ρ^j)∈O := by
  induction p with
  | nil => change ((0:K)-0)/_∈O;rw [sub_self,zero_div];exact O.zero_mem
  | node i u p ih =>
    change ((if cost i = j then Raw.node i u (shell j p) else shell j p).meaning σ -
       (if cost i = j then Raw.node i u (shell j p) else shell j p).meaning τ)/(θ*ρ^j)∈O
    split
    · next h =>
      rw [Raw.mn,Raw.mn,add_sub_add_comm,←mul_sub,add_div,mul_div_assoc]
      exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem O.toSubring u)
        (by rw [←h];exact c.monoNorm i)) ih
    · exact ih

theorem Window.rest (c : Window O σ τ C ρ θ) (n : ℕ) (p : Raw) :
    Tiny134 O (θ*ρ^n) ((p.meaning σ-(head n p).meaning σ)-
      (p.meaning τ-(head n p).meaning τ)) := by
  induction p with
  | nil =>
    change Tiny134 O _ ((0-0)-(0-0))
    rw [sub_self]
    exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O _ (((Raw.node i u p).meaning σ -
      (if cost i ≤ n then Raw.node i u (head n p) else head n p).meaning σ) -
      ((Raw.node i u p).meaning τ -
      (if cost i ≤ n then Raw.node i u (head n p) else head n p).meaning τ))
    split
    · rw [Raw.mn,Raw.mn,Raw.mn,Raw.mn,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
      exact ih
    · next h =>
      have a := c.excess (k:=0) (d:=n) (m:=i) (Nat.zero_le _) (by rw [←cost_eq]; exact Nat.lt_of_not_ge h)
      rw [pow_zero,one_mul] at a
      rw [Raw.mn,Raw.mn,add_sub_assoc _ _ ((head n p).meaning σ),add_sub_assoc _ _ ((head n p).meaning τ),add_sub_add_comm,←mul_sub]
      exact (a.num u).add ih

theorem Window.full (c : Window O σ τ C ρ θ) (q : Raw) :
    (q.meaning σ-q.meaning τ)/θ∈O := by
  have x := c.piece 0 q
  rw [←CutBB.head_zero,pow_zero,mul_one] at x
  have y := c.rest 0 q
  rw [pow_zero,mul_one,sub_sub_sub_comm] at y
  have d := O.toSubring.add_mem (as_member y) x
  rwa [←add_div,sub_add_cancel] at d

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
