import QSR.Release2.a3_turn.turn_chart
import QSR.TokamakClock
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Parameter-dependent Hadamard division on a genuine two-sided open
rectangle. The divisor is constructed by integration along radial segments. -/
noncomputable section
namespace QSR.TurnChart
open Real Set Filter MeasureTheory QSR.Target
open scoped ContDiff Topology Interval
set_option maxHeartbeats 1700000

def strip (r : ℝ) (I : Set ℝ) : Set Plane := (Ioo (-r) r) ×ˢ I
def radialJet (k : ℕ) (f : Plane→ℝ) (t : ℝ) := iteratedDeriv k (fun u => f (u,t)) 0

private theorem radial_slice {f : Plane→ℝ} {p : Plane} (sf : ContDiffAt ℝ ∞ f p) :
    HasDerivAt (fun w => f (w,p.2)) (radialD f p) p.1 :=
  (sf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (f:=fun w : ℝ => (w,p.2)) p.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) rfl

theorem divide_zero_jets_identified (j : ℕ) {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (f : Plane→ℝ) (sf : ∀ p∈strip r I,ContDiffAt ℝ ∞ f p)
    (vanishes : ∀ k<j,∀ t∈I,radialJet k f t=0) :
    ∃ g : Plane→ℝ,(∀ p∈strip r I,ContDiffAt ℝ ∞ g p) ∧ (∀ p∈strip r I,f p=p.1^j*g p) ∧
      ∀ t∈I,(j.factorial:ℝ)*g (0,t)=radialJet j f t := by
  induction j generalizing f with
  | zero => exact ⟨f,sf,by simp,by simp [radialJet]⟩
  | succ j ih =>
    have zmem : (0:ℝ)∈Ioo (-r) r := ⟨neg_neg_of_pos rp,rp⟩
    have box : IsOpen (strip r I) := isOpen_Ioo.prod op
    have sz (t) (it : t∈I) : f (0,t)=0 := by
      simpa [radialJet] using vanishes 0 (Nat.zero_lt_succ _) t it
    have next (k : ℕ) (hk : k<j) (t : ℝ) (ht : t∈I) : radialJet k (radialD f) t=0 := by
      have germ : (fun s => radialD f (s,t))=ᶠ[𝓝 0] deriv (fun s => f (s,t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds zmem] with s sm using (radial_slice (sf (s,t) ⟨sm,ht⟩)).deriv.symm
      exact (germ.iteratedDeriv_eq k).trans (by
        simpa only [radialJet,iteratedDeriv_succ'] using vanishes (k+1) (Nat.succ_lt_succ hk) t ht)
    obtain ⟨g,sg,fac,lead⟩ := ih (radialD f) (fun u h => smooth_radial (sf u h)) next
    let G := fun p : Plane => ∫ u in (0:ℝ)..1, u^j*g (u*p.1,p.2)
    have reach {s : ℝ} (h : s∈Ioo (-r) r) {u : ℝ} (v : u∈uIcc (0:ℝ) 1) : u*s∈Ioo (-r) r := by
      rw [uIcc_of_le zero_le_one] at v
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg v.1]
      exact (mul_le_of_le_one_left (abs_nonneg s) v.2).trans_lt (abs_lt.mpr h)
    have smoothG (p : Plane) (hp : p∈strip r I) : ContDiffAt ℝ ∞ G p := by
      apply tokamak_fixed_interval_integral_smooth (a:=0) (b:=1) (D:=strip r I) (F:=fun z : Plane×ℝ => z.2^j*g (z.2*z.1.1,z.1.2)) box _ hp
      intro w hw t ht
      have h : (t*w.1,w.2)∈strip r I := ⟨reach hw.1 ht,hw.2⟩
      exact (contDiffAt_snd.pow j).mul ((sg _ h).comp (w,t)
        (((contDiffAt_snd.mul (contDiffAt_fst.comp _ contDiffAt_fst))).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)))
    refine ⟨G,smoothG,?_,?_⟩
    swap
    · intro t ht
      have germ : (fun s => radialD f (s,t))=ᶠ[𝓝 0] deriv (fun s => f (s,t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds zmem] with s sm using (radial_slice (sf (s,t) ⟨sm,ht⟩)).deriv.symm
      have eqn : radialJet j (radialD f) t=radialJet (j+1) f t := by
        rw [radialJet,radialJet,iteratedDeriv_succ']; exact germ.iteratedDeriv_eq j
      calc
        _=(j.factorial:ℝ)*g (0,t) := by
          simp only [G,mul_zero,intervalIntegral.integral_mul_const,integral_pow,one_pow,
            zero_pow (Nat.succ_ne_zero j),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
          field_simp
          ring
        _=radialJet (j+1) f t := (lead t ht).trans eqn
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have d (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
        HasDerivAt (fun v => f (v*s,t)) (s^(j+1)*(u^j*g (u*s,t))) u := by
      have mem : (u*s,t)∈strip r I := ⟨reach hs hu,ht⟩
      have hd := (radial_slice (sf _ mem)).comp u ((hasDerivAt_id u).mul_const s)
      rw [fac _ mem] at hd
      convert hd using 1
      dsimp; rw [mul_pow,pow_succ]; ring
    have ct : ContDiff ℝ ∞ (fun u : ℝ => (u*s,t)) := (contDiff_id.mul contDiff_const).prodMk contDiff_const
    have intbl : IntervalIntegrable (fun u : ℝ => s^(j+1)*(u^j*g (u*s,t))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      intro u hu
      have mem : (u*s,t)∈strip r I := ⟨reach hs hu,ht⟩
      exact (continuousAt_const.mul ((continuousAt_id.pow j).mul
        ((sg _ mem).continuousAt.comp (f:=fun y : ℝ => (y*s,t)) ct.continuous.continuousAt))).continuousWithinAt
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt d intbl
    rw [intervalIntegral.integral_const_mul] at eqn
    simpa [G,sz t ht] using eqn.symm

theorem divide_zero_jets (j : ℕ) {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (f : Plane→ℝ) (sf : ∀ p∈strip r I,ContDiffAt ℝ ∞ f p)
    (vanishes : ∀ k<j,∀ t∈I,radialJet k f t=0) :
    ∃ g : Plane→ℝ,(∀ p∈strip r I,ContDiffAt ℝ ∞ g p) ∧ ∀ p∈strip r I,f p=p.1^j*g p := by
  obtain ⟨g,sg,fac,_⟩ := divide_zero_jets_identified j rp op f sf vanishes
  exact ⟨g,sg,fac⟩

/-- If the values and the first j-1 transverse derivatives are constant along
the face, the constant profile is simply the radial trace at any fixed t₀. -/
theorem divide_constant_jets_identified (j : ℕ) {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (T : Plane→ℝ) (st : ∀ p∈strip r I,ContDiffAt ℝ ∞ T p) {t₀ : ℝ} (h₀ : t₀∈I)
    (flat : ∀ k<j,∀ t∈I,radialJet k T t=radialJet k T t₀) :
    ∃ f : Plane→ℝ,(∀ p∈strip r I,ContDiffAt ℝ ∞ f p) ∧
      (∀ p∈strip r I,T p=T (p.1,t₀)+p.1^j*f p) ∧
      ∀ t∈I,(j.factorial:ℝ)*f (0,t)=radialJet j T t-radialJet j T t₀ := by
  let H := fun p : Plane => T (p.1,t₀)
  have sh (p : Plane) (hp : p∈strip r I) : ContDiffAt ℝ ∞ H p :=
    (st (p.1,t₀) ⟨hp.1,h₀⟩).comp p (contDiffAt_fst.prodMk contDiffAt_const)
  have jets (k : ℕ) (t : ℝ) (ht : t∈I) :
      radialJet k (fun p => T p-H p) t=radialJet k T t-radialJet k T t₀ := by
    let sT := fun v : ℝ => T (v,t)
    let sH := fun v : ℝ => T (v,t₀)
    have zmem : (0:ℝ)∈Ioo (-r) r := ⟨neg_neg_of_pos rp,rp⟩
    have s1 : ContDiffAt ℝ k sT 0 := contDiffAt_infty.mp (show ContDiffAt ℝ ∞ sT 0 from (st (0,t) ⟨zmem,ht⟩).comp 0 (contDiffAt_id.prodMk contDiffAt_const)) k
    have s2 : ContDiffAt ℝ k sH 0 := contDiffAt_infty.mp (show ContDiffAt ℝ ∞ sH 0 from (st (0,t₀) ⟨zmem,h₀⟩).comp 0 (contDiffAt_id.prodMk contDiffAt_const)) k
    exact iteratedDeriv_sub s1 s2
  obtain ⟨f,sf,fac,lead⟩ := divide_zero_jets_identified j rp op (fun p => T p-H p)
    (fun p hp => (st p hp).sub (sh p hp)) (fun k hk t ht => (jets k t ht).trans (sub_eq_zero.mpr (flat k hk t ht)))
  exact ⟨f,sf,(fun p hp => by have h:=fac p hp; change T p-H p=_ at h; change T p=H p+_; linarith),
    fun t ht => (lead t ht).trans (jets j t ht)⟩

theorem divide_constant_jets (j : ℕ) {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (T : Plane→ℝ) (st : ∀ p∈strip r I,ContDiffAt ℝ ∞ T p) {t₀ : ℝ} (h₀ : t₀∈I)
    (flat : ∀ k<j,∀ t∈I,radialJet k T t=radialJet k T t₀) :
    ∃ f : Plane→ℝ,(∀ p∈strip r I,ContDiffAt ℝ ∞ f p) ∧
      ∀ p∈strip r I,T p=T (p.1,t₀)+p.1^j*f p := by
  obtain ⟨f,sf,fac,_⟩ := divide_constant_jets_identified j rp op T st h₀ flat
  exact ⟨f,sf,fac⟩

#print axioms divide_zero_jets_identified
#print axioms divide_constant_jets_identified

#print axioms divide_zero_jets
#print axioms divide_constant_jets
end QSR.TurnChart
