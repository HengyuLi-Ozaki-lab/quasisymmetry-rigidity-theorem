import BodyCandidate

/-! Compare two proposed cubic solutions over a common quadratic section.
Endpoint differences for the numerator use the original flux density. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

variable {p : ℝ → AtPoint} {w : Params ℝ ℝ} {l : Fin 5 → ℝ}
    {F V B X W G : ℝ → Jets}
variable (a : Trial p w l F V B) (b : Trial p w l X W G)
    (low : ∀ s n, n ≤ 2 → ∀ j, F s n j = X s n j)

theorem fixed_flux : Below (fluxI w l) (fluxI w l) 3 :=
  ⟨fun _ _ _ => rfl,(current_low w l (by decide : 3 ≤ 4)).axis⟩

theorem flux_axis : fluxI w l 0 0 = 1 := by
  simp [fluxI,current,density,term,form,ψ]

include a in
theorem num_axis (s : ℝ) : num (p s) w l (F s) (V s) 0 0 = eT := by
  simp [num,conv,flux_axis,AtPoint.spin,(a.test s).origin,(a.test s).base,scale,eT]

include a b low

theorem compare_vel (s : ℝ) : Below (V s) (W s) 3 := by
  refine ⟨?_,fun j hj => (a.test s).outV _ (by decide) j (Nat.pos_of_ne_zero hj)⟩
  intro n hn j
  by_cases z : n = 0
  · subst n
    by_cases k : j = 0
    · subst j
      exact (a.test s).base.trans (b.test s).base.symm
    · rw [(a.test s).outV _ (by decide) _ (Nat.pos_of_ne_zero k),
        (b.test s).outV _ (by decide) _ (Nat.pos_of_ne_zero k)]
  have e (t : ℝ) := low t n (by omega) j
  rw [a.vel _ _ (by omega) (by omega),b.vel _ _ (by omega) (by omega),e s,
    show (fun t => F t n j) = fun t => X t n j from funext e]

theorem compare_num (s : ℝ) :
    Below (num (p s) w l (F s) (V s)) (num (p s) w l (X s) (W s)) 3 := by
  have v := compare_vel a b low s
  have r := conv_lower scale (by simp [scale]) (by simp [scale])
    (fixed_flux (w:=w) (l:=l)) v
  constructor
  · intro n hn j
    simp only [num,Pi.add_apply,r.same n hn,AtPoint.spin,low s n (by omega)]
  · intro j hj
    simp [num,r.axis j hj,AtPoint.spin,(a.test s).origin,scale,hj]

theorem num_delta (s : ℝ) (j : ℕ) :
    num (p s) w l (F s) (V s) 3 j - num (p s) w l (X s) (W s) 3 j =
    V s 3 j - W s 3 j + ((p s).spin (F s) 3 j - (p s).spin (X s) 3 j) := by
  have d := conv_split scale (by simp [scale]) (by simp [scale]) (by decide : 0 < 3)
    (fixed_flux (w:=w) (l:=l)) (compare_vel a b low s) j
  have one (z : Triple) : scale 1 z = z := by simp [scale]
  simp only [sub_self,zero_add,flux_axis,one] at d
  simp only [num,Pi.add_apply]
  rw [← d]
  abel

end QSR.Integration.Ord.Lead.Perm.Body
