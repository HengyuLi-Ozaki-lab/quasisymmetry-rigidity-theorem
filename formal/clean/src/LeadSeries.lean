import LeadReduce

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Good (q : m.interval → E) := ContDiff ℝ ∞ (fun t => q (center h t))
def Smooth (q : m.interval → Series E) := ∀ n j, Good h (fun s => q s n j)

theorem sd {f : m.interval → ℝ} (g : Good h f) : Good h (m.D f) := by
  have e : sample h (m.D f) = deriv (sample h f) := funext (center_rate h f)
  change ContDiff ℝ ∞ (sample h (m.D f))
  rw [e]
  have d : ContDiff ℝ ∞ (sample h f) := g
  exact (d.fderiv_right (m:=∞) (by decide)).clm_apply contDiff_const

theorem sconv {x : m.interval → Series E} {y : m.interval → Series F}
    (z : E → F → G) (sm : ContDiff ℝ ∞ (fun p : E × F => z p.1 p.2))
    (a : Smooth h x) (b : Smooth h y) :
    Smooth h (fun i => conv z (x i) (y i)) := by
  intro n j
  unfold Good conv
  apply ContDiff.sum
  intro r _
  apply ContDiff.sum
  intro s _
  exact sm.comp ((show ContDiff ℝ ∞ _ from a r s).prodMk (b (n-r) (j-s)))

theorem srest {x : m.interval → Series E} (l : ℕ) (a : Smooth h x) :
    Smooth h (fun i => restrict l (x i)) := by
  intro n j
  simp only [restrict]
  split_ifs
  · exact a n j
  · exact contDiff_const

theorem sdot : ContDiff ℝ ∞ (fun p : Vec ℝ × Vec ℝ => dot p.1 p.2) := by
  unfold dot
  fun_prop

theorem scross : ContDiff ℝ ∞ (fun p : Vec ℝ × Vec ℝ => cross p.1 p.2) := by
  unfold cross
  fun_prop

theorem sscale : ContDiff ℝ ∞ (fun p : ℝ × Vec ℝ => scale p.1 p.2) := by
  unfold scale
  fun_prop

theorem scal {q : m.interval → Vec ℝ} (c : ℝ) (a : Good h q) :
    Good h (fun t => scale c (q t)) := by
  exact sscale.comp ((contDiff_const (c:=c)).prodMk a)

theorem sshift {q : m.interval → Series (Vec ℝ)} (a : Smooth h q) :
    Smooth h (fun s => dX (q s)) ∧ Smooth h (fun s => dY (q s)) ∧
      Smooth h (fun s => radial (q s)) := by
  exact ⟨fun n j => scal h _ (a (n+1) j),fun n j => scal h _ (a (n+1) (j+1)),
    fun n j => scal h _ (a n j)⟩

variable (r : Remaining)

theorem sarc {q : m.interval → Series (Vec ℝ)} (a : Smooth h q) :
    Smooth h (arc (m.params r) q) := by
  intro n j
  by_cases hn : n = 0
  · simp only [arc,hn,if_true]
    exact contDiff_const
  have z : ContDiff ℝ ∞ (fun s => q (center h s) n j) := a n j
  have dx := sd h (f:=fun i => (q i n j).1) z.fst
  have dy := sd h (f:=fun i => (q i n j).2.1) z.snd.fst
  have dz := sd h (f:=fun i => (q i n j).2.2) z.snd.snd
  have k : Good h (m.params r).k :=
    contDiff_iff_contDiffAt.mpr fun t => (h.analytic t).2.1.contDiffAt
  have u : Good h (m.params r).τ :=
    contDiff_iff_contDiffAt.mpr fun t => (h.analytic t).2.2.1.contDiffAt
  unfold Good at *
  simp only [arc,hn,if_false,show (m.params r).D = m.D from rfl]
  exact (dx.sub (k.mul z.snd.fst)).prodMk
    (((dy.add (k.mul z.fst)).sub (u.mul z.snd.snd)).prodMk (dz.add (u.mul z.snd.fst)))

theorem snum {q : m.interval → Series (Vec ℝ)} (l : ℕ) (a : Smooth h q) :
    Smooth h (numerator (m.params r) l q) := by
  have g := srest h l a
  have cn : Smooth h (fun _ => current (m.params r)) := fun _ _ => contDiff_const
  have b := sconv h scale sscale cn (srest h l (sarc h r a))
  have c : Smooth h (fun s => jterm (m.params r) (restrict l (q s))) := by
    intro n j
    simp only [jterm]
    split_ifs
    · exact (show ContDiff ℝ ∞ _ from scal h ((m.params r).b * (j+1)) (g n (j+1))).sub contDiff_const
    · exact (show ContDiff ℝ ∞ _ from scal h ((m.params r).b * (j+1)) (g n (j+1))).sub (scal h ((m.params r).a * (↑n+1-j)) (g n (j-1)))
  intro n j
  exact (show ContDiff ℝ ∞ _ from b n j).add (c n j)

end QSR.Integration.Ord.Lead
