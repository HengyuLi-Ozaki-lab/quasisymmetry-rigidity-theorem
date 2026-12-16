import HeightGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)
noncomputable def linear (p : Data) : Bool := every (fun i => decide (digit i 1=0)) p.p

noncomputable def euler (d : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ y =>
    .cons i (u*((digit i 0:ℤ)-d)) y)
noncomputable def radial (p : Data) : Data :=
  ⟨p.ok,p.b,p.d,2*p.s,euler p.d p.p⟩

variable {σ : ℕ → ℝ}
theorem cap_euler {b : ℕ} {q : Raw} (d : ℕ) (h : q.cap b) :
    (euler d q).cap b := by
  induction q with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap b (.cons i _ (euler d p))
    unfold Raw.cons
    split
    · exact ih h.2
    exact ⟨h.1,ih h.2⟩

theorem evaluate_node (i : ℕ) (u : ℤ) (e : digit i 1=0) :
    (fun s => (u:ℝ)*value (sigma m r C σ s) i) =
      kp m r (digit i 0) * (fun _ => (u:ℝ)*value (three m C σ) i) := by
  ext s
  simp only [mono_eq,Pi.mul_apply,kp_nat,Pi.pow_apply,e,pow_zero,mul_one]
  ring

theorem evaluate_cons (i : ℕ) (u : ℤ) (q : Raw) :
    rawVal m r C σ (.cons i u q)=
      (fun s => (u:ℝ)*value (sigma m r C σ s) i)+rawVal m r C σ q := by
  ext s
  exact Raw.cons_spec _ _ _ _

include g
theorem term_mem (i : ℕ) (u : ℤ) :
    (fun s => (u:ℝ)*value (sigma m r C σ s) i)∈g.A :=
  (g.mono_bound i u).mem

theorem raw_mem (q : Raw) : rawVal m r C σ q∈g.A := by
  induction q with
  | nil => exact g.A.zero_mem
  | node i u p ih => exact g.A.add_mem (g.term_mem _ _) ih

theorem raw_rate (d : ℕ) {q : Raw}
    (hq : every (fun i => decide (digit i 1=0)) q=true) :
    (m.params r).D (rawVal m r C σ q) =
      (rawVal m r C σ (euler d q) + (fun _ => (d:ℝ))*rawVal m r C σ q) *
        (fun _ => (1:ℝ)/2)*w m r := by
  induction q with
  | nil =>
    change (m.params r).D 0=(0+(fun _ => (d:ℝ))*0)*(fun _ => (1:ℝ)/2)*w m r
    rw [show (m.params r).D 0=0 from g.dc 0,mul_zero,zero_add,zero_mul,zero_mul]
  | node i u p ih =>
    have hv : (decide (digit i 1=0) && every (fun i => decide (digit i 1=0)) p)=true := hq
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hv
    have eq : rawVal m r C σ (.node i u p) =
        (fun s => (u:ℝ)*value (sigma m r C σ s) i)+rawVal m r C σ p := rfl
    have ev : euler d (.node i u p) = .cons i (u*((digit i 0:ℤ)-d)) (euler d p) := rfl
    rw [eq,g.add (g.term_mem i u) (g.raw_mem p),ih b,ev,evaluate_cons,
      evaluate_node i _ (of_decide_eq_true a),evaluate_node i _ (of_decide_eq_true a),
      g.mul (g.kp_mem _) (g.sub (g.const _)),g.rate_nat,g.dc]
    ext s
    simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    ring

theorem den_mem (p : Data) : den m r p ∈ g.A :=
  g.A.mul_mem (g.sub (g.const _)) (g.A.pow_mem (g.A.mul_mem g.kA (g.sub (g.const _))) _)
theorem den_rate (p : Data) : (m.params r).D (den m r p) =
    den m r p*(fun _ => (p.d:ℝ)/2)*w m r := by
  have de : den m r p=kp m r p.d*(fun _ => (p.s:ℝ)*m.a^p.d) := by
    ext s
    simp only [den,kp_nat,Pi.mul_apply,Pi.pow_apply,mul_pow]
    ring
  rw [de,g.mul (g.kp_mem _) (g.sub (g.const _)),g.rate_nat,g.dc]
  ring

theorem Fits.axial {x : m.interval → ℝ} {p : Data} (f : Fits m r C σ x p)
    (h : linear p=true) (ax : x∈g.A) :
    Fits m r C σ ((m.params r).D x) ((radial p).mul (.atom 1)) := by
  intro s ok
  have po : p.ok=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨hs,cap,_⟩ := f s po
  have eq : rawVal m r C σ p.p=x*den m r p := by
    ext z
    rw [Pi.mul_apply,rawVal,(f z po).2.2,den,← mul_assoc]
    rfl
  have diff := g.raw_rate (σ:=σ) p.d h
  rw [eq,g.mul ax (g.den_mem _),g.den_rate] at diff
  have co := point_fits (m:=m) (r:=r) (C:=C) (σ:=σ) (radial p)
    (mul_ne_zero (by decide : (2:ℕ)≠0) hs) (cap_euler p.d cap)
  have h1 := (co s).mul (Correct.atom (sigma m r C σ s) 1)
  have res : (m.params r).D x s=point m r C σ (radial p) s*sigma m r C σ s 1 := by
    have e := congrFun diff s
    simp only [Pi.mul_apply,Pi.add_apply] at e
    have nz := den_ne (r:=r) hs s
    have den2 : den m r (radial p) s=2*den m r p s := by
      simp [den,radial]; ring
    rw [point,Pi.div_apply,den2,show sigma m r C σ s 1=w m r s by rfl]
    change _ = rawVal m r C σ (euler p.d p.p) s / (2 * den m r p s) * w m r s
    field_simp
    linear_combination 2*e
  rw [res]
  exact h1 ok
end QSR.Integration.LiveSx.Rings
