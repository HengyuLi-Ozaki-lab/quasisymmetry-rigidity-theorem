import Rat31

/-! Closure of the rational jet functions under directional
differentiation. Congruence uses the openness of the curvature chart. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open Filter
open scoped Topology

private theorem local_eq {f g : Jet → ℝ}
    (e : ∀ t, Lead.k t.1 ≠ 0 → f t = g t) {t : Jet} (ht : Lead.k t.1 ≠ 0) :
    f =ᶠ[𝓝 t] g := by
  have h : ContinuousAt (fun y : Jet => Lead.k y.1) t := by
    unfold Lead.k
    fun_prop
  filter_upwards [h.eventually_ne ht] with y hy
  exact e y hy

theorem Rat.diffAt {n : ℕ} {f : Jet → ℝ} (hf : Rat n f) {t : Jet} (ht : Lead.k t.1 ≠ 0) :
    DifferentiableAt ℝ f t := by
  induction hf with
  | up _ _ b => exact b
  | const r => exact differentiableAt_const _
  | k => exact differentiableAt_fst.fst.fst
  | j => exact differentiableAt_fst.fst.snd
  | d => exact differentiableAt_fst.snd.fst.fst
  | e => exact differentiableAt_fst.snd.fst.snd
  | i => exact differentiableAt_fst.snd.snd.fst
  | f => exact differentiableAt_fst.snd.snd.snd
  | x => exact differentiableAt_snd.fst
  | y => exact differentiableAt_snd.snd
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | neg _ a => exact a.neg
  | mul _ _ a b => exact a.mul b
  | div _ _ nz a b =>
    simp only [div_eq_mul_inv]
    exact (a.hasFDerivAt.mul
      ((hasDerivAt_inv (nz t ht)).comp_hasFDerivAt t b.hasFDerivAt)).differentiableAt
  | congr _ h a => exact a.congr_of_eventuallyEq (local_eq h ht).symm

private theorem coord {n : ℕ} {f : Jet → ℝ} {v : Jet → Jet} {L : Jet →L[ℝ] ℝ}
    (h : ∀ t, HasFDerivAt f L t) (a : Rat n (fun t => L (v t))) :
    Rat n (fun t => fderiv ℝ f t (v t)) := by
  apply a.congr
  intro t _
  rw [(h t).fderiv]

theorem Rat.dif {n : ℕ} {f : Jet → ℝ} {v : Jet → Jet} (hf : Rat n f) (hv : Vector v) :
    Rat (n+1) (fun t => fderiv ℝ f t (v t)) := by
  obtain ⟨hk,hj,hd,he,hi,hf₂,hx,hy⟩ := hv
  induction hf with
  | const r =>
    apply (Rat.fixed 0).congr
    intro t _
    rw [(hasFDerivAt_const (𝕜:=ℝ) r t).fderiv]
    rfl
  | k => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).fst.fst) hk
  | j => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).fst.snd) hj
  | d => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).snd.fst.fst) hd
  | e => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).snd.fst.snd) he
  | i => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).snd.snd.fst) hi
  | f => exact coord (fun t => (hasFDerivAt_fst (𝕜:=ℝ) (p:=t)).snd.snd.snd) hf₂
  | x => exact coord (fun t => (hasFDerivAt_snd (𝕜:=ℝ) (p:=t)).fst) hx
  | y => exact coord (fun t => (hasFDerivAt_snd (𝕜:=ℝ) (p:=t)).snd) hy
  | up _ le ih => exact ih.up (Nat.add_le_add_right le 1)
  | add a b da db =>
    apply (da.add db).congr
    intro t ht
    rw [((a.diffAt ht).hasFDerivAt.add (b.diffAt ht).hasFDerivAt).fderiv]
    rfl
  | sub a b da db =>
    apply (da.sub db).congr
    intro t ht
    rw [((a.diffAt ht).hasFDerivAt.sub (b.diffAt ht).hasFDerivAt).fderiv]
    rfl
  | neg a da =>
    apply da.neg.congr
    intro t ht
    rw [(a.diffAt ht).hasFDerivAt.neg.fderiv]
    rfl
  | @mul i j f g a b da db =>
    have ha := a.mul db
    have hb := b.mul da
    rw [← Nat.add_assoc] at ha
    rw [← Nat.add_assoc,Nat.add_comm j i] at hb
    apply (ha.add hb).congr
    intro t ht
    rw [((a.diffAt ht).hasFDerivAt.mul (b.diffAt ht).hasFDerivAt).fderiv]
    rfl
  | div a b nz da db =>
    have u := (b.pow 2).inv (fun t h => pow_ne_zero _ (nz t h))
    apply ((a.mul (u.neg.mul db)).add ((b.inv nz).left da)).congr
    intro t ht
    have h := (hasDerivAt_inv (nz t ht)).comp_hasFDerivAt t (b.diffAt ht).hasFDerivAt
    simp only [Function.comp_def] at h
    simp only [div_eq_mul_inv]
    rw [((a.diffAt ht).hasFDerivAt.mul h).fderiv]
    rfl
  | congr _ h da =>
    apply da.congr
    intro t ht
    rw [(local_eq h ht).fderiv_eq]

theorem formalVector (z : Pair) : Vector (fun t => (lowRate t,z)) :=
  ⟨Rat.d.up (by decide),Rat.e.up (by decide),Rat.i,Rat.f,Rat.x,Rat.y,Rat.fixed z.1,Rat.fixed z.2⟩

theorem Rat.formal {n : ℕ} {f : Jet → ℝ} {z : Pair} (hf : Rat n f) : Rat (n+1) (Lead.formalD z f) :=
  hf.dif (formalVector z)

end QSR.Integration.Ord.JetWeight
