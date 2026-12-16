import Assembly9

/-! Change of the common fifth-degree term in the two scalar data.
The weighted pairing changes by exactly that term. Its unweighted
version and all degree-four curl coefficients are unchanged. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

structure TopChange (w t : Data) : Prop where
  mass : ∀ n, n < 5 → ∀ j, t.mass n j = w.mass n j
  flux : ∀ n, n < 5 → ∀ j, t.flux n j = w.flux n j
  common : ∀ j, t.flux 5 j - w.flux 5 j = t.mass 5 j - w.mass 5 j
  radial : ∀ j, t.rad 5 j = w.rad 5 j
  pair : ∀ j, t.pair 5 j - w.pair 5 j = t.mass 5 j - w.mass 5 j
  vol : ∀ j, t.vol 4 j = w.vol 4 j
  rot : ∀ j, t.rot 4 j = w.rot 4 j

variable {w t : Data}

private theorem scale_delta5 {A C : Form} {Y : Jets}
    (u : Below A C 5) (v : Below Y Y 5) (zero : Y 0 0 = eT) (j : ℕ) :
    conv scale A Y 5 j - conv scale C Y 5 j = scale (A 5 j - C 5 j) eT := by
  rw [conv_split scale (by simp [scale]) (by simp [scale]) (by decide) u v,
    sub_self,add_zero,zero]
  simp [scale,eT]

theorem Test.top {p : AtPoint} {F V B : Jets} (a : Test 3 p w F V B)
    (d : TopChange w t) : Test 3 p t F V B := by
  have v : Below V V 5 := ⟨fun _ _ _ => rfl,fun i hi => a.outV _ (by decide) i
    (Nat.pos_of_ne_zero hi)⟩
  have b : Below B B 5 := ⟨fun _ _ _ => rfl,fun i hi => a.outB _ (by decide) i
    (Nat.pos_of_ne_zero hi)⟩
  have B₀ : B 0 0 = eT := by
    have eqn := a.field 0 (by decide) 0 le_rfl
    simpa [num,conv,w.mass_one,w.flux_one,AtPoint.spin,a.origin,a.base,scale,eT] using eqn
  have m : Below t.mass w.mass 5 := ⟨d.mass,t.mass_out⟩
  have f : Below t.flux w.flux 5 := ⟨d.flux,t.flux_out⟩
  have q := conv_lower scale (by simp [scale]) (by simp [scale]) f v
  have N : Below (num p t F V) (num p w F V) 5 := by
    refine ⟨fun n hn i => ?_,fun i hi => ?_⟩
    · simp only [num,Pi.add_apply,q.same n hn i]
    · simp [num,q.axis i hi,AtPoint.spin,a.origin,scale,hi]
  have D (j : ℕ) : num p t F V 5 j - num p w F V 5 j =
      scale (t.mass 5 j - w.mass 5 j) eT := by
    simp only [num,Pi.add_apply,add_sub_add_right_eq_sub,scale_delta5 f v a.base,d.common]
  refine ⟨a.origin,a.left,a.right,a.base,a.outF,a.outV,a.outB,?_,?_,?_,?_,
    a.mixed.trans (d.rot 1).symm⟩
  · intro n hn j hj
    by_cases e : n < 5
    · rw [(conv_lower scale (by simp [scale]) (by simp [scale]) m b).same n e,
        N.same n e,a.field n hn j hj]
    · obtain rfl : n = 5 := by omega
      have eqn := (scale_delta5 m b B₀ j).trans (D j).symm
      simpa only [a.field 5 hn j hj,sub_left_inj] using eqn
  · intro j hj
    have r : Below (radial F) (radial F) 5 :=
      ⟨fun _ _ _ => rfl,fun i _ => by simp [radial,scale]⟩
    have e := conv_split p.metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
      (by decide) N r j
    have h0 : radial F 0 0 = 0 := by simp [radial,scale]
    have az (y : Triple) : p.metric y 0 = 0 := by simp [AtPoint.metric]
    rw [h0,az,az,sub_self,sub_self,zero_add] at e
    exact (sub_eq_zero.mp e).trans ((a.radialEq j hj).trans (d.radial j).symm)
  · intro j hj
    have e := conv_split p.metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
      (by decide) N v j
    have at₀ (y : Triple) : p.metric y eT = y.1 := by simp [AtPoint.metric,eT]
    have top := congrArg Prod.fst (D j)
    simp only [Prod.fst_sub,scale,eT,mul_one] at top
    rw [a.base,at₀,at₀,sub_self,add_zero,top,← d.pair j] at e
    have eqn : conv p.metric (num p w F V) V 5 j = w.pair 5 j := a.pairEq j hj
    rw [eqn] at e
    exact sub_left_inj.mp e
  · exact fun j hj => (a.volumeEq j hj).trans (d.vol j).symm

variable {p : ℝ → AtPoint} {F V B : ℝ → Jets}

theorem Trial.top (a : Trial 3 p w F V B) (d : TopChange w t) : Trial 3 p t F V B :=
  ⟨fun s => (a.test s).top d, a.diff, a.vel⟩

theorem Trial.top_full (a : Trial 3 p w F V B) (d : TopChange w t)
    (hc : ∀ s j, j ≤ 4 → curl 3 (p s) (F s) (B s) j = w.rot 4 j) :
    Trial 3 p t F V B ∧ ∀ s j, j ≤ 4 → curl 3 (p s) (F s) (B s) j = t.rot 4 j :=
  ⟨a.top d, fun s j hj => (hc s j hj).trans (d.rot j).symm⟩

def Data.subtractFive (w : Data) (χ : ℕ → ℝ) : Data where
  mass := fun n j => if n = 5 then w.mass n j - χ j else w.mass n j
  flux := fun n j => if n = 5 then w.flux n j - χ j else w.flux n j
  mass_one := w.mass_one
  flux_one := w.flux_one
  mass_out := w.mass_out
  flux_out := w.flux_out
  rad := w.rad
  pair := fun n j => if n = 5 then w.pair n j - χ j else w.pair n j
  vol := w.vol
  rot := w.rot

theorem Data.changeFive (w : Data) (χ : ℕ → ℝ) : TopChange w (w.subtractFive χ) := by
  constructor
  · intro n hn j
    simp [subtractFive,show n ≠ 5 by omega]
  · intro n hn j
    simp [subtractFive,show n ≠ 5 by omega]
  · intro j
    simp [subtractFive]
  · exact fun _ => rfl
  · intro j
    simp [subtractFive]
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem Data.eraseFive (w : Data) :
    TopChange w (w.subtractFive (w.mass 5)) ∧
    (∀ j, (w.subtractFive (w.mass 5)).mass 5 j = 0) ∧
    (∀ j, (w.subtractFive (w.mass 5)).flux 5 j = w.flux 5 j - w.mass 5 j) :=
  ⟨w.changeFive _,fun _ => sub_self _,fun _ => rfl⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
