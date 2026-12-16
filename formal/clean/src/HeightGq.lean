import PointGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)
noncomputable def every (q : ℕ → Bool) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ a => q i && a)
noncomputable def verify (p : Data) :=
  p.ok && !(p.s == 0) && every (fun i => (List.range 62).all (fun j => decide (digit i j ≤ p.b))) p.p
noncomputable def below (p : Data) (d : ℤ) :=
  every (fun i => decide ((digit i 0:ℤ) ≤ d + p.d)) p.p
noncomputable def checked (p : Data) (d : ℤ) := verify p && below p d

theorem verify_ok {p : Data} (hp : verify p=true) :
    p.ok=true ∧ p.s≠0 ∧ p.p.cap p.b := by
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hp
  refine ⟨hp.1.1,hp.1.2,?_⟩
  have t := hp.2
  clear hp
  generalize p.p=q at *
  induction q with
  | nil => trivial
  | node i u p' ih =>
    change ((List.range 62).all (fun j => decide (digit i j ≤ p.b)) && _) = true at t
    have d := Bool.and_eq_true_iff.mp t
    exact ⟨fun j hj => of_decide_eq_true (List.all_eq_true.mp d.1 j (List.mem_range.mpr hj)),ih d.2⟩

variable {σ : ℕ → ℝ}
theorem Fits.from_verify {p : Data} (hp : verify p=true) :
    Fits m r C σ (point m r C σ p) p := point_fits p (verify_ok hp).2.1 (verify_ok hp).2.2

include g
theorem mono_bound (i : ℕ) (u : ℤ) :
    g.Bound (digit i 0) (fun s => (u:ℝ)*value (sigma m r C σ s) i) := by
  let z := (w m r)^digit i 1 * (fun _ => (u:ℝ)*value (three m C σ) i)
  refine ⟨z,g.R.mul_mem (g.R.pow_mem g.wR _) (g.const _),?_⟩
  ext s
  simp only [mono_eq,kp_nat,Pi.mul_apply,Pi.pow_apply,z]
  ring
theorem raw_bound {q : Raw} {d : ℤ}
    (hp : every (fun i => decide ((digit i 0:ℤ)≤d)) q=true) :
    g.Bound d (rawVal m r C σ q) := by
  induction q with
  | nil => exact Bound.zero g d
  | node i u p' ih =>
    have hv : (decide ((digit i 0:ℤ)≤d) && every (fun i => decide ((digit i 0:ℤ)≤d)) p')=true := hp
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hv
    exact ((g.mono_bound (σ:=σ) i u).up (of_decide_eq_true a)).plus (ih b)

theorem point_bound {p : Data} {d : ℤ} (hp : below p d=true) :
    g.Bound d (point m r C σ p) := by
  have eq : point m r C σ p=rawVal m r C σ p.p *
      (kp m r (-(p.d:ℤ)) * (fun _ => ((p.s:ℝ)*m.a^p.d)⁻¹)) := by
    ext s
    simp only [point,den,Pi.div_apply,Pi.mul_apply,kp_neg,Pi.pow_apply,Pi.inv_apply,
      mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  rw [eq]
  have h := (g.raw_bound (σ:=σ) hp).mul
    ((Bound.shift g (-(p.d:ℤ))).mul (Bound.const g ((p.s:ℝ)*m.a^p.d)⁻¹))
  convert h using 1
  omega

theorem Fits.bound {x : m.interval → ℝ} {p : Data} {d : ℤ}
    (f : Fits m r C σ x p) (ok : p.ok=true) (hp : below p d=true) :
    g.Bound d x := by
  rw [← f.to_point ok]
  exact g.point_bound hp

end QSR.Integration.LiveSx.Rings
