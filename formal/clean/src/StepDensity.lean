import StepData

/-! At degree four the same free homogeneous polynomial occurs in the
two scalar series. Its increment cancels from both field equations.
The rotation equation has no dependence on that polynomial. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {p : AtPoint} {w : Params ℝ ℝ} {l : Fin 5 → ℝ} {F V B : Jets}

private theorem mass_below (w : Params ℝ ℝ) (z l : Fin 5 → ℝ) :
    Below (chart w z).mass (chart w l).mass 4 := by
  refine ⟨?_,(chart w z).mass_out⟩
  intro n hn j
  simp [chart,mass,form,show n ≠ 4 by omega]

private theorem flux_below (w : Params ℝ ℝ) (z l : Fin 5 → ℝ) :
    Below (chart w z).flux (chart w l).flux 4 := by
  refine ⟨?_,(chart w z).flux_out⟩
  intro n hn j
  simp [chart,fluxI,form,show n ≠ 4 by omega]

private theorem common_delta (w : Params ℝ ℝ) (z l : Fin 5 → ℝ) (j : ℕ) :
    (chart w z).flux 4 j - (chart w l).flux 4 j =
    (chart w z).mass 4 j - (chart w l).mass 4 j := by
  simp only [chart,fluxI,mass,Pi.add_apply]
  ring

private theorem scale_delta {A C : Form} {Y : Jets}
    (u : Below A C 4) (v : Below Y Y 4) (zero : Y 0 0 = eT) (j : ℕ) :
    conv scale A Y 4 j - conv scale C Y 4 j = scale (A 4 j - C 4 j) eT := by
  rw [conv_split scale (by simp [scale]) (by simp [scale]) (by decide) u v,
    sub_self,add_zero,zero]
  simp [scale,eT]

private theorem radial_delta (w : Params ℝ ℝ) (z l : Fin 5 → ℝ) (j : ℕ) :
    (chart w z).rad 4 j = (chart w l).rad 4 j := by
  have r : Below (radialTarget w) (radialTarget w) 4 :=
    ⟨fun _ _ _ => rfl,fun i _ => by simp [radialTarget]⟩
  have d := conv_split (· * ·) zero_mul mul_zero (by decide : 0 < 4) (mass_below w z l) r j
  apply sub_eq_zero.mp
  simpa [radialTarget] using d

private theorem pair_delta (w : Params ℝ ℝ) (z l : Fin 5 → ℝ) (j : ℕ) :
    (chart w z).pair 4 j - (chart w l).pair 4 j =
    (chart w z).mass 4 j - (chart w l).mass 4 j := by
  have r : Below (strengthPair w) (strengthPair w) 4 := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro i hi
    simp [strengthPair,conv,ψ,term,hi]
  have d := conv_split (· * ·) zero_mul mul_zero (by decide : 0 < 4) (mass_below w z l) r j
  have e : strengthPair w 0 0 = 1 := by simp [strengthPair,conv,ψ,term]
  simpa only [e,mul_one,sub_self,add_zero] using d

theorem density_change (a : Test 2 p (chart w l) F V B) (z : Fin 5 → ℝ) :
    Test 2 p (chart w z) F V B := by
  have v : Below V V 4 := ⟨fun _ _ _ => rfl,fun i hi => a.outV _ (by decide) i
    (Nat.pos_of_ne_zero hi)⟩
  have b : Below B B 4 := ⟨fun _ _ _ => rfl,fun i hi => a.outB _ (by decide) i
    (Nat.pos_of_ne_zero hi)⟩
  have B₀ : B 0 0 = eT := by
    have d := a.field 0 (by decide) 0 le_rfl
    have one (z : Triple) : scale 1 z = z := by simp [scale]
    simpa [num,conv,(chart w l).mass_one,(chart w l).flux_one,one,
      AtPoint.spin,a.origin,a.base,scale,eT] using d
  have m := mass_below w z l
  have f := flux_below w z l
  have q := conv_lower scale (by simp [scale]) (by simp [scale]) f v
  have N : Below (num p (chart w z) F V) (num p (chart w l) F V) 4 := by
    refine ⟨fun n hn i => ?_,fun i hi => ?_⟩
    · simp only [num,Pi.add_apply,q.same n hn i]
    · simp [num,q.axis i hi,AtPoint.spin,a.origin,scale,hi]
  have D (j : ℕ) : num p (chart w z) F V 4 j - num p (chart w l) F V 4 j =
      scale ((chart w z).mass 4 j - (chart w l).mass 4 j) eT := by
    simp only [num,Pi.add_apply,add_sub_add_right_eq_sub,scale_delta f v a.base,
      common_delta]
  refine ⟨a.origin,a.left,a.right,a.base,a.outF,a.outV,a.outB,?_,?_,?_,?_,a.mixed⟩
  · intro n hn j hj
    by_cases t : n < 4
    · rw [(conv_lower scale (by simp [scale]) (by simp [scale]) m b).same n t,
        N.same n t,a.field n hn j hj]
    · obtain rfl : n = 4 := by omega
      have e := (scale_delta m b B₀ j).trans (D j).symm
      simpa only [a.field 4 hn j hj,sub_left_inj] using e
  · intro j hj
    have u : Below (radial F) (radial F) 4 :=
      ⟨fun _ _ _ => rfl,fun i _ => by simp [radial,scale]⟩
    have e := conv_split p.metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
      (by decide) N u j
    have h0 : radial F 0 0 = 0 := by simp [radial,scale]
    have az (v : Triple) : p.metric v 0 = 0 := by simp [AtPoint.metric]
    rw [h0,az,az,sub_self,sub_self,zero_add] at e
    exact (sub_eq_zero.mp e).trans ((a.radialEq j hj).trans (radial_delta w z l j).symm)
  · intro j hj
    have e := conv_split p.metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
      (by decide) N v j
    have at₀ (v : Triple) : p.metric v eT = v.1 := by simp [AtPoint.metric,eT]
    have top := congrArg Prod.fst (D j)
    simp only [Prod.fst_sub,scale,eT,mul_one] at top
    rw [a.base,at₀,at₀,sub_self,add_zero,top,← pair_delta w z l j] at e
    have eq : conv p.metric (num p (chart w l) F V) V 4 j = (chart w l).pair 4 j :=
      a.pairEq j hj
    rw [eq] at e
    exact sub_left_inj.mp e
  · intro j hj
    exact (a.volumeEq j hj).trans (m.same 3 (by decide) j).symm

end QSR.Integration.Ord.Lead.Perm.Body.Step
