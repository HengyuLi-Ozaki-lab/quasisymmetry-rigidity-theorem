import RelativeBI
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

theorem Window.multBound (c : Window O σ τ C ρ θ)
    (le : j ≤ n) (l : x/ρ^j∈O) (d : (x-u)/(θ*ρ^j)∈O)
    (h : Tiny134 O (ρ^(n-j)) v) (e : Tiny134 O (θ*ρ^(n-j)) (y-v)) :
    Tiny134 O (θ*ρ^n) (x*y-u*v) := by
  have a := e.mul l
  have b := h.mul d
  unfold Tiny134 at a b
  rw [div_mul_eq_mul_div,div_div,←mul_assoc,mul_comm (ρ^j),mul_assoc,←pow_add,Nat.add_sub_of_le le] at a
  rw [div_mul_eq_mul_div,div_div,mul_assoc,←pow_add,Nat.add_sub_of_le le] at b
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  exact Tiny134.add a b

theorem Window.layered (c : Window O σ τ C ρ θ) (hp : p.cap a) (hq : q.cap b)
    (s : a+b<65536) (le : j ≤ n) :
    Tiny134 O (θ*ρ^n) (((shell j p).meaning σ*q.meaning σ-(CutBB.layer n p q j).meaning σ)-
      ((shell j p).meaning τ*q.meaning τ-(CutBB.layer n p q j).meaning τ)) := by
  have e := (Raw.fast_spec σ (cap_shell j hp) (cap_head (n-j) hq) s).1
  have f := (Raw.fast_spec τ (cap_shell j hp) (cap_head (n-j) hq) s).1
  rw [CutBB.layer,e,f,←mul_sub,←mul_sub]
  exact c.multBound le (c.first.equal j p) (c.piece j p) (c.last.upper (n-j) q) (c.rest (n-j) q)

theorem Window.series (c : Window O σ τ C ρ θ) (hp : p.cap a) (hq : q.cap b)
    (s : a+b<65536) (le : j ≤ n) :
    Tiny134 O (θ*ρ^n) (((head j p).meaning σ*q.meaning σ-(telescope n p q j).meaning σ)-
      ((head j p).meaning τ*q.meaning τ-(telescope n p q j).meaning τ)) := by
  induction j with
  | zero =>
    rw [CutBB.head_zero]
    exact c.layered hp hq s le
  | succ j ih =>
    have t := ih (Nat.le_of_succ_le le)
    have u := c.layered hp hq s le
    change Tiny134 O (θ*ρ^n)
      (((head (j+1) p).meaning σ*q.meaning σ-
        ((telescope n p q j).plus (CutBB.layer n p q (j+1))).meaning σ)-
       ((head (j+1) p).meaning τ*q.meaning τ-
        ((telescope n p q j).plus (CutBB.layer n p q (j+1))).meaning τ))
    simp only [CutBB.head_succ,Raw.plus_spec,add_mul]
    convert t.add u using 1
    ring

theorem Window.cropped (c : Window O σ τ C ρ θ) (n : ℕ)
    (hp : p.cap a) (hq : q.cap b) (s : a+b<65536) :
    Tiny134 O (θ*ρ^n) ((p.meaning σ*q.meaning σ-(product n p q).meaning σ)-
      (p.meaning τ*q.meaning τ-(product n p q).meaning τ)) := by
  have t := c.series hp hq s (le_refl n)
  have i := c.first.equal 0 q
  rw [pow_zero,div_one,←CutBB.head_zero] at i
  have j := c.first.upper 0 q
  unfold Tiny134 at j
  rw [pow_zero,div_one] at j
  have q0 := O.toSubring.add_mem (as_member j) i
  rw [sub_add_cancel] at q0
  have f := c.multBound (n:=n) (j:=0) (x:=q.meaning σ) (u:=q.meaning τ)
    (y:=p.meaning σ-(head n p).meaning σ) (v:=p.meaning τ-(head n p).meaning τ)
    (Nat.zero_le n) (by rwa [pow_zero,div_one]) (by rw [pow_zero,mul_one];exact c.full _)
  rw [Nat.sub_zero] at f
  have w := f (c.last.upper n p) (c.rest n p)
  unfold product
  convert w.add t using 1
  ring

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
