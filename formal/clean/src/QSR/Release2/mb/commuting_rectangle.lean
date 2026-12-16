import QSR.Release2.mb.commuting_estimate

/-! The bracket is required only on the invariant set S. The two complete
compactly supported fields may have arbitrary brackets elsewhere. -/
noncomputable section
set_option autoImplicit false
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target Set Filter Asymptotics
open scoped Topology ContDiff NNReal

private theorem transported_step {X Y : Field} (F : GlobalFlow X) (G : GlobalFlow Y)
    (sx : ContDiff ℝ ∞ X) (sy : ContDiff ℝ ∞ Y) (cx : HasCompactSupport X) (cy : HasCompactSupport Y)
    {S : Set V} (fx : ∀ t,MapsTo (F.atTime t) S S) (gy : ∀ t,MapsTo (G.atTime t) S S)
    (bracket : ∀ z∈S, fderiv ℝ Y z (X z)=fderiv ℝ X z (Y z))
    {x : V} (mem : x∈S) {t : ℝ} (tp : 0≤t) (s : ℝ) :
    HasDerivAt (fun q => F.atTime t (G.atTime q x)) (Y (F.atTime t (G.atTime s x))) s := by
  let y := G.atTime s x
  obtain ⟨C,est⟩ := flow_transport_quadratic F G sx sy cx cy tp (x:=y)
    (fun r _ => bracket _ (fx r (gy s mem)))
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (𝕜:=ℝ) (by norm_num : 1<2))
  apply IsBigO.of_bound C
  filter_upwards with h
  have shift : G.atTime (s+h) x=G.atTime h y := by rw [add_comm,G.add]
  simpa only [shift,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)] using est h

/-- Two global time maps commute for arbitrary real times if their original
bracket vanishes on the invariant set, without any initial-data smoothness
assumption on the chosen solutions. -/
theorem flow_rectangle {X Y : Field} (F : GlobalFlow X) (G : GlobalFlow Y)
    (sx : ContDiff ℝ ∞ X) (sy : ContDiff ℝ ∞ Y) (cx : HasCompactSupport X) (cy : HasCompactSupport Y)
    {S : Set V} (fx : ∀ t,MapsTo (F.atTime t) S S) (gy : ∀ t,MapsTo (G.atTime t) S S)
    (bracket : ∀ z∈S, fderiv ℝ Y z (X z)=fderiv ℝ X z (Y z)) :
    ∀ x∈S, ∀ t s : ℝ, F.atTime t (G.atTime s x)=G.atTime s (F.atTime t x) := by
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cy sy (by simp)
  have forward (x : V) (mem : x∈S) {t : ℝ} (tp : 0≤t) (s : ℝ) :
      F.atTime t (G.atTime s x)=G.atTime s (F.atTime t x) := by
    have h := ODE_solution_unique_univ (v:=fun _ => Y) (s:=fun _ => univ) (t₀:=0)
      (fun _ => lip.lipschitzOnWith)
      (fun r => ⟨transported_step F G sx sy cx cy fx gy bracket mem tp r,mem_univ _⟩)
      (fun r => ⟨G.velocity (F.atTime t x) r,mem_univ _⟩)
      (by simp only [G.zero] : F.atTime t (G.atTime 0 x)=G.atTime 0 (F.atTime t x))
    exact congrFun h s
  intro x mem t s
  by_cases tp : 0≤t
  · exact forward x mem tp s
  have h := forward _ (fx t mem) (neg_nonneg.mpr (le_of_not_ge tp)) s
  have e := congrArg (F.atTime t) h
  simpa only [F.add,add_neg_cancel,neg_add_cancel,F.zero] using e.symm

#print axioms flow_rectangle
end QSR.CommutingFlows
