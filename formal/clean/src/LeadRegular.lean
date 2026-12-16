import LeadSeries

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem smoothY {n : ℕ} {p : Fin n → m.interval → ℝ}
    (g : ∀ i, Good h (p i)) (i : ℕ) : Good h (atY p i) := by
  unfold atY
  split
  · exact g _
  · exact contDiff_const

theorem smooth_k : Good h (m.params r).k :=
  contDiff_iff_contDiffAt.mpr fun t => (h.analytic t).2.1.contDiffAt

theorem smooth_S : Good h (m.params r).S :=
  contDiff_iff_contDiffAt.mpr fun t => (h.analytic t).2.2.2.2.contDiffAt

theorem smoothFirst :
    Good h (fun t => 1/(m.params r).k t) ∧
    Good h (fun t => (m.params r).k t * (m.params r).S t) := by
  have a := smooth_k h r
  have b := smooth_S h r
  unfold Good at *
  exact ⟨contDiff_const.div a (fun t => (m.k_pos r _).ne'),a.mul b⟩

theorem smoothLower (n : ℕ) (q : m.interval → Series (Vec ℝ))
    (g : Smooth h q) :
    let l := completeLower (m.params r) n q
    (∀ i, Good h (l.rad i)) ∧ (∀ i, Good h (l.lng i)) ∧ (∀ i, Good h (l.vol i)) := by
  have f := srest h n g
  obtain ⟨a,b,d⟩ := sshift h f
  have e := snum h r n g
  have v := srest h n (sarc h r g)
  have x := sconv h dot sdot e d
  have y := sconv h dot sdot e v
  have z := sconv h dot sdot v (sconv h cross scross a b)
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact (show ContDiff ℝ ∞ _ from x n i.val).sub contDiff_const
  · exact (show ContDiff ℝ ∞ _ from y n i.val).sub contDiff_const
  · exact (show ContDiff ℝ ∞ _ from z (n-1) i.val).sub contDiff_const

theorem smoothSolve {n : ℕ} (l : Lower ℝ m.interval n)
    (a : ∀ i, Good h (l.rad i)) (b : ∀ i, Good h (l.lng i)) (c : ∀ i, Good h (l.vol i)) :
    let p := solve (frame (m.params r)) l
    (∀ i, Good h (p.t i)) ∧ (∀ i, Good h (p.u i)) ∧ (∀ i, Good h (p.v i)) := by
  let f := frame (m.params r)
  let p := solve f l
  have k : Good h f.k := smooth_k h r
  have j : Good h f.S := smooth_S h r
  have t (i) : Good h (p.t i) := by
    change Good h (fun s => -l.rad i s / (n:ℝ))
    have r := a i
    unfold Good at *
    exact r.neg.div_const _
  have sp (i : ℕ) : Good h (spin f n (atY p.t) i) := by
    have pre := smoothY h t (i+1)
    have post := smoothY h t (i-1)
    unfold spin
    split_ifs
    · exact (contDiff_const.mul pre).sub contDiff_const
    · exact (contDiff_const.mul pre).sub (contDiff_const.mul post)
  have ux (i) : Good h (p.u i) := by
    change Good h (fun s => (l.lng i s + (2*m.D (p.t i) s +
       spin f n (atY p.t) i.val s)) / (2*f.k s))
    have l₁ := b i
    have l₂ := sd h (t i)
    have l₃ := sp i.val
    exact ((show ContDiff ℝ ∞ _ from l₁).add ((contDiff_const.mul l₂).add l₃)).div
      (contDiff_const.mul k) (fun x => mul_ne_zero (by norm_num) (m.k_pos r _).ne')
  refine ⟨t,ux,fun i => ?_⟩
  change Good h (fun s => -(l.vol i s + area f p.u i s) * f.k s / ((i.val:ℝ)+1))
  have l₁ := c i
  have l₂ := ux i.castSucc
  have l₃ := ux i.succ
  simp only [area]
  unfold Good at l₁ l₂ l₃ k j ⊢
  exact ((l₁.add (k.mul ((contDiff_const.mul l₂).sub
    ((j.mul contDiff_const).mul l₃)))).neg.mul k).div_const _

theorem blank (n i : ℕ) : Good h (fun t => posVec (emptyPos n : Position ℝ m.interval n) t i) := by
  cases i <;> simp only [posVec,emptyPos,vCoeff,atY] <;> split_ifs <;>
    change Good h (fun _ => (0:Vec ℝ)) <;> exact contDiff_const

theorem linear {p : Position ℝ m.interval 2}
    (s : ∀ i, Good h (fun t => posVec p t i)) :
    Smooth h (pos (m.params r) p (emptyPos 3)) := by
  obtain ⟨a,b⟩ := smoothFirst h r
  intro n i
  cases n with
  | zero => exact contDiff_const
  | succ n =>
    cases n with
    | zero =>
      match i with
      | 0 => exact contDiff_const.prodMk ((show ContDiff ℝ ∞ _ from a).prodMk b)
      | 1 => exact contDiff_const.prodMk (contDiff_const.prodMk (smooth_k h r))
      | _+2 => exact contDiff_const
    | succ n =>
      match n with
      | 0 => exact s i
      | 1 => exact blank h 3 i
      | _+2 => exact contDiff_const

theorem qSmooth :
    Smooth h (pos (m.params r) (qpos m r) (emptyPos 3)) := by
  have l := linear h r (p:=emptyPos 2) (blank h 2)
  obtain ⟨a,b,c⟩ := smoothLower h r 2 _ l
  obtain ⟨t,u,v⟩ := smoothSolve h r _ a b c
  have y : Good h (qpos m r).h := by
    have eq : (qpos m r).h = fun i => middle (par m r) (low m i.val) := funext (qh r h)
    rw [eq]
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have j := analytic_J h x
    have z : ContDiffAt ℝ ∞ (low m) x := j.contDiffAt.prodMk
      (j.deriv.contDiffAt.prodMk j.deriv.deriv.contDiffAt)
    exact (sm_middle (c:=par m r) (y:=low m x) m.a_ne (Pivot.positive h x).ne').comp x z
  have bin (i : ℕ) : Good h (vCoeff (qpos m r) i) := by
    cases i with
    | zero => exact y
    | succ i => exact smoothY h v i
  apply linear
  intro i
  exact (show ContDiff ℝ ∞ _ from smoothY h t i).prodMk
    ((show ContDiff ℝ ∞ _ from smoothY h u i).prodMk (bin i))

theorem regular : Regular h r := by
  obtain ⟨a,b,c⟩ := smoothLower h r 3 _ (qSmooth h r)
  obtain ⟨t,u,v⟩ := smoothSolve h r _ a b c
  have diff {f : m.interval → ℝ} (d : Good h f) : Differentiable ℝ (sample h f) :=
    (show ContDiff ℝ ∞ (sample h f) from d).differentiable (by decide)
  exact ⟨diff (t 1),diff (t 2),diff (t 3),diff (v 1),diff (u 3),diff (v 2)⟩

theorem actual_H (s : ℝ) (choice : SecondModel) : H m r s = noFifth h r s :=
  reduction h r (regular h r) s choice

end QSR.Integration.Ord.Lead
