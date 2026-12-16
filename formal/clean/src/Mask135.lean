import Van135
import Split135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000
variable {O : ValuationSubring K} {σ : ℕ → K} {t y z s : K}

noncomputable def mask135 (h n : ℕ) (rel : Bool) (p : ℕ) : Bool :=
  let m := digit p 12 + digit p 14 + digit p 15 + digit p 16 + digit p 17
  let k := m + 2*digit p 13 - (h+digit p 1)
  let i := digit p 9 - k
  let j := digit p 13 - k
  let b := digit p 1 - k
  let e := h + b - (2*j + m)
  decide (b+k=digit p 1 ∧ i+k=digit p 9 ∧ j+k=digit p 13 ∧ h+b=e+2*j+m ∧ n≤b ∧
     (if rel then (1≤e+j ∧ (n<b ∨ 1<e+j ∨ 0 < i ∨ 0<k))
      else (n<b ∨ 0<e ∨ 0<j ∨ 0 < i ∨ 0<k)))

noncomputable def keep135 (h n : ℕ) (rel : Bool) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r => if mask135 h n rel i then r else Raw.node i u r)
noncomputable def check135 (h n : ℕ) (rel : Bool) (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep135 h n rel p.code.p))

theorem Side135.mono (c : Side135 O σ t y z s) {h n p : ℕ} {rel : Bool}
    (mask : mask135 h n rel p = true) :
    Tiny134 O ((if rel then t^n*s else t^n)/y^h) (Pack.value σ p) := by
  unfold mask135 at mask
  dsimp only at mask
  obtain ⟨r,mr,hx⟩ := split135 c.mem c.jets c.xy p
  obtain ⟨hb,hi,hj,he,le,hp⟩ := of_decide_eq_true mask
  have split {b i j k : ℕ} (rb : b+k=digit p 1) (ri : i+k=digit p 9) (rj : j+k=digit p 13) :
      y ^ (digit p 12 + digit p 14 + digit p 15 + digit p 16 + digit p 17) * Pack.value σ p =
      σ 1 ^ (b+k) * σ 9 ^ (i+k) * σ 13 ^ (j+k) * r := by rwa [rb,ri,rj]
  have eq := rewrite135 c.ny c.gt c.zy he (split hb hi hj)
  unfold Tiny134
  rw [div_div_eq_mul_div,mul_comm (Pack.value σ p),eq]
  cases rel
  · exact van135 c mr le hp
  · exact vanS135 c mr le hp.1 hp.2

theorem Side135.discard (c : Side135 O σ t y z s) (h n : ℕ) (rel : Bool) (p : Raw) :
    Tiny134 O ((if rel then t^n*s else t^n)/y^h) (p.meaning σ-(keep135 h n rel p).meaning σ) := by
  induction p with
  | nil =>
    change Tiny134 O _ (0-0)
    unfold Tiny134
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if mask135 h n rel i then keep135 h n rel p else Raw.node i u (keep135 h n rel p)).meaning σ)
    by_cases drop : mask135 h n rel i = true
    · rw [if_pos drop,Raw.mn,add_sub_assoc]
      exact ((c.mono drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [if_neg drop,Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

theorem Side135.sound (c : Side135 O σ t y z s) {h n : ℕ} {rel : Bool} {p : Form65}
    (test : check135 h n rel p = true) : Tiny134 O ((if rel then t^n*s else t^n)/y^h) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep135 h n rel p.code.p) = .nil := by
    cases h : imag131 (keep135 h n rel p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep135 h n rel p.code.p)
  rw [hp] at eq
  have raw := c.discard h n rel p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Tiny134 O _ (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower

