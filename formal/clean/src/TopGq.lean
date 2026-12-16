import EulerGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)

noncomputable def uniform (x : Data) (d : ℤ) : Bool :=
  every (fun i => decide (digit i 1=0 ∧ (digit i 0:ℤ)=d+x.d)) x.p
def Mono (m : Mark Ω B Ψ) (r : Remaining) (d : ℤ) (x : m.interval → ℝ) :=
  ∃ t : ℝ, x=kp m r d*(fun _ => t)
variable {σ : ℕ → ℝ} {x y : m.interval → ℝ} {d e : ℤ}

theorem mono_raw {q : Raw}
    (v : every (fun i => decide (digit i 1=0 ∧ (digit i 0:ℤ)=d)) q=true) :
    Mono m r d (rawVal m r C σ q) := by
  induction q with
  | nil => exact ⟨0,by ext s;change 0=(_ : ℝ)*0;ring⟩
  | node i u p ih =>
    have h : (decide (digit i 1=0 ∧ (digit i 0:ℤ)=d) &&
      every (fun i => decide (digit i 1=0 ∧ (digit i 0:ℤ)=d)) p)=true := v
    obtain ⟨b,w⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,t⟩ := of_decide_eq_true b
    obtain ⟨a,ha⟩ := ih w
    refine ⟨u*value (three m C σ) i + a,?_⟩
    change (fun s => (u:ℝ)*value (sigma m r C σ s) i)+rawVal m r C σ p=_
    rw [ha,evaluate_node i u l,t]
    ext s
    simp [mul_add]

theorem mono_point {q : Data} (v : uniform q d=true) :
    Mono m r d (point m r C σ q) := by
  obtain ⟨u,hu⟩ := mono_raw (m:=m) (r:=r) (C:=C) (σ:=σ) v
  refine ⟨u / ((q.s:ℝ)*m.a^q.d),?_⟩
  rw [point,hu,kp_add,kp_nat]
  ext s
  simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,den,mul_pow]
  have nk : (m.params r).k s^q.d≠0 := pow_ne_zero _ (m.k_pos r s).ne'
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  calc
    _ = kp m r d s * (u*((m.a^q.d)⁻¹*(q.s:ℝ)⁻¹)) *
        (((m.params r).k s)^q.d * (((m.params r).k s)^q.d)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ nk,mul_one,mul_inv_rev]

include g
theorem top_vanish (h : g.Bound e x) (hx : Mono m r d x) (lt : e<d) : x=0 := by
  obtain ⟨a,rfl⟩ := hx
  by_cases hn : a=0
  · ext s; simp [hn]
  have t := h.mul (Bound.const g a⁻¹)
  have eq : (kp m r d * (fun _ => a)) * (fun _ => a⁻¹) = kp m r d := by
    ext s
    simp only [Pi.mul_apply,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  rw [eq,add_zero] at t
  exact (t.no_pos lt).elim

theorem split_linear (h : g.Bound e (x+y*w m r)) (hx : Mono m r d x)
    (hy : Mono m r d y) (lt : e<d) : x=0 ∧ y=0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  let f := fun (_ : m.interval) => u
  let z := fun (_ : m.interval) => v
  have nd : kp m r d * (fun _ => u^2+m.a*m.b*v^2)=0 := by
    apply g.top_vanish (e:=d-1) _ ⟨_,rfl⟩ (by omega)
    have a := (h.up (show e≤d-1 by omega)).mul
      (g.small (g.R.sub_mem (g.const u) (g.R.mul_mem (g.const v) g.wR)))
    rw [add_zero] at a
    have hsq : g.Bound (-1) (w m r ^2+(fun _ => m.a*m.b)) := by
      have eq : w m r ^2+(fun _ => m.a*m.b)=(fun _ => C)*kp m r (-((2:ℕ):ℤ)) -
          (fun _ => m.a^2)*kp m r (-((4:ℕ):ℤ)) := by
        delta w
        rw [g.w2,kp_neg,kp_neg]
        ring
      rw [eq]
      exact (((Bound.const g C).mul (Bound.shift g _)).up (by decide)).sub
        (((Bound.const g _).mul (Bound.shift g _)).up (by decide))
    have js := (((Bound.shift g d).mul (Bound.const g v)).mul (Bound.const g v)).mul hsq
    rw [add_zero,add_zero,show d + -1=d-1 by omega] at js
    convert a.plus js using 1
    ext s
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,w]
    ring
  have zero : u^2+m.a*m.b*v^2=0 :=
    (mul_eq_zero.mp (congrFun nd ⟨0,by simpa only [Mark.interval,Set.mem_setOf_eq,mul_zero]
      using m.arc.origin⟩)).resolve_left (zpow_ne_zero _ (m.k_pos r _).ne')
  have cu := add_eq_zero_iff_of_nonneg (sq_nonneg u) (mul_nonneg
    m.laws.elliptic.le (sq_nonneg v)) |>.mp zero
  have nu := sq_eq_zero_iff.mp cu.1
  have nv := sq_eq_zero_iff.mp ((mul_eq_zero.mp cu.2).resolve_left m.laws.elliptic.ne')
  subst u v
  constructor <;> ext s <;> simp

end QSR.Integration.LiveSx.Rings
