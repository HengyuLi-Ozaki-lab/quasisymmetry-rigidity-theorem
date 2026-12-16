import OrbitRingsSz

noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)

def kp (m : Mark Ω B Ψ) (r : Remaining) (n : ℤ) (s : m.interval) : ℝ :=
  (m.params r).k s ^ n

theorem kp_zero : kp m r 0=1 := by ext; simp [kp]
theorem kp_one : kp m r 1=(m.params r).k := by ext; simp [kp]
theorem kp_nat (n : ℕ) : kp m r (n:ℤ)=(m.params r).k^n := by ext; simp [kp]
theorem kp_add (i j : ℤ) : kp m r (i+j)=kp m r i * kp m r j := by
  ext s
  exact zpow_add₀ (m.k_pos r s).ne' i j
theorem kp_neg (n : ℕ) : kp m r (-(n:ℤ))=((m.params r).k)⁻¹^n := by
  ext s
  simp [kp,inv_pow]
theorem kp_nonpos {n : ℤ} (hn : n≤0) : kp m r n∈g.R := by
  rw [show n = -((-n).toNat:ℤ) by omega,kp_neg]
  exact g.R.pow_mem g.invR _
theorem kp_mem (n : ℤ) : kp m r n∈g.A := by
  by_cases hn : n≤0
  · exact g.sub (g.kp_nonpos hn)
  rw [show n = (n.toNat:ℤ) by omega,kp_nat]
  exact g.A.pow_mem g.kA _
theorem kp_opp (n : ℤ) : kp m r n * kp m r (-n)=1 := by
  rw [← kp_add,add_neg_cancel,kp_zero]

def Bound (g : Rings m r C) (d : ℤ) (x : m.interval → ℝ) : Prop :=
  ∃ y∈g.R, x=kp m r d*y

theorem small {x : m.interval → ℝ} (h : x∈g.R) : g.Bound 0 x :=
  ⟨x,h,by rw [kp_zero,one_mul]⟩

namespace Bound
variable {g} {x y : m.interval → ℝ} {d e : ℤ}
theorem mem (h : g.Bound d x) : x∈g.A := by
  obtain ⟨y,hy,rfl⟩ := h
  exact g.A.mul_mem (g.kp_mem _) (g.sub hy)
theorem zero (g : Rings m r C) (d : ℤ) : g.Bound d 0 :=
  ⟨0,g.R.zero_mem,by rw [mul_zero]⟩
theorem up (h : g.Bound d x) (e₀ : d≤e) : g.Bound e x := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨kp m r (d-e)*y,g.R.mul_mem (g.kp_nonpos (by omega)) hy,?_⟩
  rw [←mul_assoc,←kp_add,show e+(d-e)=d by omega]
theorem plus (h : g.Bound d x) (k : g.Bound d y) : g.Bound d (x+y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨u+v,g.R.add_mem hu hv,(mul_add _ _ _).symm⟩
theorem add (h : g.Bound d x) (k : g.Bound e y) : g.Bound (max d e) (x+y) :=
  (h.up (le_max_left _ _)).plus (k.up (le_max_right _ _))
theorem sub (h : g.Bound d x) (k : g.Bound d y) : g.Bound d (x-y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨u-v,g.R.sub_mem hu hv,(mul_sub _ _ _).symm⟩
theorem neg (h : g.Bound d x) : g.Bound d (-x) := by
  simpa only [zero_sub] using (zero g d).sub h
theorem mul (h : g.Bound d x) (k : g.Bound e y) : g.Bound (d+e) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨u*v,g.R.mul_mem hu hv,by rw [kp_add];ring⟩
theorem const (g : Rings m r C) (c : ℝ) : g.Bound 0 (fun _ => c) :=
  g.small (g.const c)
theorem shift (g : Rings m r C) (d : ℤ) : g.Bound d (kp m r d) :=
  ⟨1,g.R.one_mem,by rw [mul_one]⟩
theorem no_pos (h : g.Bound d (kp m r e)) (lt : d<e) : False := by
  obtain ⟨y,hy,eq⟩ := h
  have yy : kp m r (e-d)=y := by
    rw [sub_eq_add_neg,kp_add,eq,mul_right_comm,kp_opp,one_mul]
  let j := (e-d-1).toNat
  apply g.out j
  rw [← kp_nat,show ((j+1:ℕ):ℤ)=e-d by dsimp [j];omega,yy]
  exact hy
end Bound
end QSR.Integration.LiveSx.Rings
