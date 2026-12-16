import DCAverage
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
variable {K : Set V} {f g p : Smooth} {F : Triple} {t h : ℝ}

theorem eq_ord (f g : Smooth) (e : ∀ x, f x = g x) : f = g := by
  apply Smooth.mk.injEq .. |>.mpr
  exact funext e

theorem av_add (i : Idx) (h : ℝ) (f g : Smooth) : av i h (f+g) = av i h f + av i h g := by
  apply eq_ord
  intro x
  have ct (u : Smooth) : Continuous (fun s => u (x+jump i h s)) :=
    u.regular.continuous.comp (by unfold jump; fun_prop)
  exact intervalIntegral.integral_add ((ct f).intervalIntegrable ..) ((ct g).intervalIntegrable ..)

theorem Poisson.av (eq : Poisson f F) (i : Idx) (h : ℝ) :
    Poisson (DC.av i h f) (fun j => DC.av i h (F j)) := by
  have e : lap f = total (fun j => D j (F j)) := eq_ord _ _ (fun x => by rw [total_val,eq x])
  have r := congrArg (DC.av i h) e
  simp only [lap,total,av_add] at r
  intro x
  rw [← total_val (fun j => D j (DC.av i h (F j))) x]
  simp only [lap,total,av_D,r]

def box (h : ℝ) (f : Smooth) := av 2 h (av 1 h (av 0 h f))

theorem nested (hh : 0 ≤ h) (K : Set V) :
    cthickening h (cthickening h (cthickening h K)) ⊆ cthickening (3*h) K := by
  rw [show 3*h=h+h+h by ring]
  exact (cthickening_cthickening_subset hh hh (cthickening h K)).trans
    (cthickening_cthickening_subset (add_nonneg hh hh) hh K)

theorem Small.weaken {L : Set V} (hf : Small K f) (sub : K ⊆ L) :
    Small L f := Set.Subset.trans hf sub

theorem boxSmall (hf : Small K f) (hh : 0 ≤ h) :
    Small (cthickening (3*h) K) (box h f) := by
  unfold box
  exact (((hf.av 0 hh).av 1 hh).av 2 hh).weaken (nested hh K)

theorem stable_split (hh : 0 ≤ h) (st : Stable t h p (cthickening (3*h) K)) :
    Stable t h p K ∧ Stable t h p (cthickening h K) ∧
      Stable t h p (cthickening h (cthickening h K)) := by
  refine ⟨st.mono (fun x hx => mem_cthickening_of_dist_le x x _ _ hx
    (by rw [dist_self]; positivity)), st.mono (cthickening_mono (by linarith) _),?_⟩
  exact st.mono ((cthickening_cthickening_subset hh hh K).trans (cthickening_mono (by linarith) _))

theorem box_edge (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (st : Stable t h p (cthickening (3*h) K)) (i : Idx) :
    h^2*mass t p (D i (box h f)) ≤ 160*mass t p f := by
  obtain ⟨s₀,s₁,s₂⟩ := stable_split hh st
  have a := hf.av 0 hh
  have b := a.av 1 hh
  have l := contract s₀ k hf hh 0
  have m := contract s₁ k.cthickening a hh 1
  have e (j : Idx) := mul_le_mul_of_nonneg_left
    (contract s₂ k.cthickening.cthickening (b.diff j) hh 2) (sq_nonneg h)
  unfold box
  fin_cases i
  · have d := mul_le_mul_of_nonneg_left
      (contract s₁ k.cthickening (a.diff 0) hh 1) (sq_nonneg h)
    have u := e 0
    simp only [av_D] at u
    simp only [av_D] at d
    have v := edge s₀ k hf hh 0
    simp only [av_D] at v
    change h^2 * mass t p (D 0 _) ≤ _
    simp only [av_D]
    linarith only [u,d,v]
  · change h^2 * mass t p (D 1 _) ≤ _
    rw [av_D]
    linarith only [e 1,edge s₁ k.cthickening a hh 1,l]
  · change h^2 * mass t p (D 2 _) ≤ _
    linarith only [edge s₂ k.cthickening.cthickening b hh 2,l,m]

theorem undo (st : Stable t h p K) (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (i : Idx) : mass t p f ≤ 2*mass t p (av i h f) + 8*h^2*mass t p (D i f) := by
  let g := av i h f
  have cg := (hf.av i hh).cs k.cthickening
  have cf := hf.cs k
  have v := val_int t p cg
  have w := val_int t p (CS_sub cg cf)
  have a : mass t p f ≤ 2*(mass t p g + mass t p (g-f)) := by
    simp only [mass_eq]
    rw [← integral_add v w, ← integral_const_mul]
    apply integral_mono (val_int t p cf) ((v.add w).const_mul _)
    intro x
    simp only [Pi.add_apply,val,sub_val]
    nlinarith only [sq_nonneg (expScale t p x * (2*g x-f x))]
  unfold g at a
  linarith only [a,near st k hf hh i]

theorem box_undo (k : IsCompact K) (hf : Small K f) (hh : 0 ≤ h)
    (st : Stable t h p (cthickening (3*h) K)) :
    mass t p f ≤ 8*mass t p (box h f) + 512*h^2*sumMass t p (fun i => D i f) := by
  obtain ⟨s₀,s₁,s₂⟩ := stable_split hh st
  have a := hf.av 0 hh
  have b := a.av 1 hh
  have l := undo s₀ k hf hh 0
  have m := undo s₁ k.cthickening a hh 1
  have n := undo s₂ k.cthickening.cthickening b hh 2
  have r (i : Idx) := mul_le_mul_of_nonneg_left (contract s₀ k (hf.diff i) hh 0) (sq_nonneg h)
  have u := mul_le_mul_of_nonneg_left (contract s₁ k.cthickening (a.diff 2) hh 1) (sq_nonneg h)
  simp only [av_D] at m n u
  simp only [box,sumMass,Fin.sum_univ_three]
  linarith only [l,m,n,u,r 1,r 2,mul_nonneg (sq_nonneg h) (pos t p (D 0 f)),
    mul_nonneg (sq_nonneg h) (pos t p (D 1 f))]

theorem lap_mass (eq : Poisson f F) (k : IsCompact K)
    (ff : ∀ i, Small K (F i)) (t : ℝ) (p : Smooth) :
    mass t p (lap f) ≤ 4*sumMass t p (fun i => D i (F i)) := by
  have e : lap f = total (fun j => D j (F j)) := eq_ord _ _ (fun x => by rw [total_val,eq x])
  have c (i : Idx) := (ff i |>.diff i).cs k
  rw [e]
  simp only [total,sumMass,Fin.sum_univ_three]
  linarith only [mass_add t p (CS_add (c 0) (c 1)) (c 2),mass_add t p (c 0) (c 1),
      pos t p (D 2 (F 2))]

theorem box_lap (eq : Poisson f F) (k : IsCompact K)
    (ff : ∀ i, Small K (F i)) (hh : 0 ≤ h)
    (st : Stable t h p (cthickening (3*h) K)) :
    h^2*mass t p (lap (box h f)) ≤ 640*sumMass t p F := by
  have q := ((eq.av 0 h).av 1 h).av 2 h
  have e := lap_mass (f:=box h f) (F:=fun i => box h (F i)) q k.cthickening
    (fun i => boxSmall (ff i) hh) t p
  have b := mul_le_mul_of_nonneg_left e (sq_nonneg h)
  simp only [sumMass,Fin.sum_univ_three] at b ⊢
  linarith only [b,box_edge k (ff 0) hh st 0,box_edge k (ff 1) hh st 1,box_edge k (ff 2) hh st 2]
end QSR.DC
