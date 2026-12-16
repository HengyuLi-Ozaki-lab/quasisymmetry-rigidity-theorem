import FiveGauge
import FiveProfileAlgebra
import FiveTop

/-! Standard fifth-degree data. After choosing the radial row, the
fifth-degree current remains a single unknown polynomial along the axis.
Its coefficients include the common shift used to remove the fifth
density coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open FiveGauge

def chart5 (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (g : ℕ → ℝ) (n3 : ℝ)
    (desired : ℕ → ℝ) : Data where
  mass := mass w l
  mass_one := (chart w l).mass_one
  mass_out := (chart w l).mass_out
  flux n j := if n = 5 then g j else fluxI w l n j
  flux_one := (chart w l).flux_one
  flux_out := (chart w l).flux_out
  rad _ j := desired j
  pair := (chart w l).pair
  vol := (chart w l).vol
  rot _ j := target4 w l n3 j

def current5 (d : Data) (c : ℝ) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (desired : ℕ → ℝ) (j : ℕ) :=
  d.flux 5 j - turn c (correction d desired) j + mass w l 5 j - d.mass 5 j

variable {w : Params ℝ ℝ} {l : Fin 5 → ℝ} {n3 c : ℝ} {d : Data}
    {p : ℝ → AtPoint} {F V B : ℝ → Jets}

private theorem first_entries
    (hm : ∀ n, n ≤ 4 → ∀ j, d.mass n j = mass w l n j)
    (hi : ∀ n, n ≤ 4 → ∀ j, d.flux n j = fluxI w l n j) :
    Linear d := by
  unfold Linear
  rw [hm 1 (by decide),hm 1 (by decide),hi 1 (by decide),hi 1 (by decide)]
  exact chart_linear w l

private theorem strength_delta
    (hm : ∀ n, n ≤ 4 → ∀ j, d.mass n j = mass w l n j)
    (hp : d.pair = conv (· * ·) d.mass (strengthPair w)) (j : ℕ) :
    (chart w l).pair 5 j - d.pair 5 j = mass w l 5 j - d.mass 5 j := by
  have m : Below (mass w l) d.mass 5 :=
    ⟨fun n hn i => (hm n (by omega) i).symm,(chart w l).mass_out⟩
  have b : Below (strengthPair w) (strengthPair w) 5 := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro i he
    simp [strengthPair,conv,ψ,term,he]
  have h0 : strengthPair w 0 0 = 1 := by simp [strengthPair,conv,ψ,term]
  have eq := conv_split (· * ·) zero_mul mul_zero (by decide) m b j
  rw [hp]
  simpa only [h0,mul_one,sub_self,add_zero] using eq

/-- Only the six in-range values of the radial row are tested. -/
private theorem reset_rad (a : Trial 3 p d F V B) (desired : ℕ → ℝ)
    (h : ∀ j, j ≤ 5 → d.rad 5 j = desired j) :
    Trial 3 p {d with rad := fun _ j => desired j} F V B := by
  refine ⟨?_,a.diff,a.vel⟩
  intro s
  have b := a.test s
  exact ⟨b.origin,b.left,b.right,b.base,b.outF,b.outV,b.outB,b.field,
    fun j hj => (b.radialEq j hj).trans (h j hj),b.pairEq,b.volumeEq,b.mixed⟩

private theorem to_chart5 (c : ℝ) (desired : ℕ → ℝ)
    (hm : ∀ n, n ≤ 4 → ∀ j, d.mass n j = mass w l n j)
    (hi : ∀ n, n ≤ 4 → ∀ j, d.flux n j = fluxI w l n j)
    (hp : d.pair = conv (· * ·) d.mass (strengthPair w)) (hv : d.vol = d.mass)
    (hr : ∀ j, d.rot 4 j = target4 w l n3 j) :
    TopChange {changeData d c (correction d desired) with rad := fun _ j => desired j}
      (chart5 w l (current5 d c w l desired) n3 desired) := by
  refine ⟨fun n hn j => (hm n (by omega) j).symm,?_,?_,fun _ => rfl,
    strength_delta hm hp,?_,fun j => (hr j).symm⟩
  · intro n hn j
    simp only [changeData,chart5,if_neg hn.ne,hi n (by omega)]
  · intro j
    simp only [changeData,chart5,current5,if_true]
    ring
  · intro j
    change mass w l 4 j = d.vol 4 j
    rw [hv,hm 4 le_rfl]

theorem standardize (a : Trial 3 p d F V B) (hc : ∀ s, (p s).c = c)
    (hm : ∀ n, n ≤ 4 → ∀ j, d.mass n j = mass w l n j)
    (hi : ∀ n, n ≤ 4 → ∀ j, d.flux n j = fluxI w l n j)
    (hp : d.pair = conv (· * ·) d.mass (strengthPair w)) (hv : d.vol = d.mass)
    (hr : ∀ j, d.rot 4 j = target4 w l n3 j)
    (hrot : ∀ s j, j ≤ 4 → curl 3 (p s) (F s) (B s) j = d.rot 4 j)
    (desired : ℕ → ℝ) :
    ∃ (g : ℕ → ℝ) (F' V' B' : ℝ → Jets),
      Trial 3 p (chart5 w l g n3 desired) F' V' B' ∧
      (∀ s j, j ≤ 4 → curl 3 (p s) (F' s) (B' s) j = target4 w l n3 j) ∧
      ∀ s n, n ≤ 4 → ∀ j, F' s n j = F s n j ∧ V' s n j = V s n j ∧ B' s n j = B s n j := by
  obtain ⟨b,ray,eq,lo⟩ := retarget a (first_entries hm hi) hc desired
  have t := reset_rad b desired ray
  obtain ⟨trial,rot⟩ := t.top_full (to_chart5 c desired hm hi hp hv hr)
    (fun s j hj => (eq s j).trans (hrot s j hj))
  exact ⟨current5 d c w l desired,_,_,_,trial,rot,lo⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
