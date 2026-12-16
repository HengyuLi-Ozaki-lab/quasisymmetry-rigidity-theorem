import FiveGaugeBase

/-! Fourth-degree volume and curl are insensitive to the fifth-degree
change of tangential gauge. This calculation does not need the value of
any fifth-order scalar flux coefficient. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
open QSR.Projection.Gauged

variable {p : AtPoint} {w : Data} {F V B : Jets}

def dx (χ : ℕ → ℝ) (j : ℕ) := (5-(j:ℝ))*χ j
def dy (χ : ℕ → ℝ) (j : ℕ) := ((j:ℝ)+1)*χ (j+1)

theorem metric_split {A C H R : Jets} {a b x y : Triple} {n j : ℕ} (p : AtPoint)
    (hn : 0 < n) (ha : Change A C n j a x) (hb : Change H R n j b y) :
    conv p.metric A H n j - conv p.metric C R n j =
      p.metric x b + p.metric a y := by
  rw [conv_split p.metric (by simp [AtPoint.metric]) (by simp [AtPoint.metric])
    hn ha.toBelow hb.toBelow,ha.origin,hb.origin,← ha.top,← hb.top]
  simp only [AtPoint.metric,Prod.fst_sub,Prod.snd_sub]
  ring

theorem columns (A : ℝ → Triple) (linear : ∀ r t, scale r (A t) = A (r*t))
    (χ : ℕ → ℝ) (F : Jets) (support : ∀ j, 1 < j → F 1 j = 0) (j : ℕ) :
    Change (dX (shift A χ F)) (dX F) 4 j (F 1 0) (A (dx χ j)) ∧
    Change (dY (shift A χ F)) (dY F) 4 j (F 1 1) (A (dy χ j)) := by
  have lo (n : ℕ) (hn : n ≤ 3+1) (i : ℕ) : shift A χ F n i = F n i :=
    shift_lo A χ F (by omega) i
  obtain ⟨hx,hy⟩ := mixed_columns lo (by
    intro i hi
    rw [lo 1 (by decide),support i hi])
  have dist (r : ℝ) (x : Triple) (t : ℝ) :
      scale r (x + A t) - scale r x = A (r*t) := by
    rw [← linear]
    simp [scale,mul_add]
  refine ⟨⟨hx,?_,?_⟩,⟨hy,?_,?_⟩⟩
  · simp [dX,shift,scale]
  · simp only [dX,show 4+1 = (5:ℕ) by decide,shift_hi,dist,dx]
    norm_num
  · simp [dY,shift,scale]
  · simp only [dY,show 4+1 = (5:ℕ) by decide,shift_hi,dist,dy]

theorem volume (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) :
    conv dot (shift (normal p) χ V)
      (conv cross (dX (shift tangent χ F)) (dY (shift tangent χ F))) 4 j =
      conv dot V (conv cross (dX F) (dY F)) 4 j := by
  obtain ⟨hx,hy⟩ := columns tangent (by simp [tangent,scale]) χ F
    (a.outF 1 (by decide)) j
  have d : Change (shift (normal p) χ V) V 4 j eT 0 := by
    refine ⟨⟨fun _ hn => shift_lo _ _ _ (by omega),?_⟩,a.base,?_⟩
    · exact fun i hi => a.outV 0 (by decide) i (Nat.pos_of_ne_zero hi)
    · rw [shift_lo _ _ _ (by decide),sub_self]
  apply sub_eq_zero.mp
  rw [dot_split (by decide) d (cross_split (by decide) hx hy)]
  simp [dot,cross,eT,tangent]

theorem curl_delta (a : Test 3 p w F V B) (χ : ℕ → ℝ) (j : ℕ) :
    curl 3 p (shift tangent χ F) (shift (normal p) χ B) j - curl 3 p F B j =
      ((B 1 0).1-1)*dy χ j - (B 1 1).1*dx χ j := by
  obtain ⟨fx,fy⟩ := columns tangent (by simp [tangent,scale]) χ F
    (a.outF 1 (by decide)) j
  obtain ⟨bx,byy⟩ := columns (normal p) (by
    intro r t
    simp [normal,scale]
    constructor <;> ring) χ B (a.outB 1 (by decide)) j
  rw [curl,curl,sub_sub_sub_comm,metric_split p (by decide) bx fy,
    metric_split p (by decide) byy fx,a.left,a.right,
    (duality p (dx χ j)).2,(duality p (dy χ j)).1]
  simp [AtPoint.metric,tangent]
  ring

theorem curl_eq {P : ℝ → AtPoint} {X W G : ℝ → Jets} (a : Trial 3 P w X W G)
    (lin : Linear w) (χ : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    curl 3 (P s) (shift tangent χ (X s)) (shift (normal (P s)) χ (G s)) j =
      curl 3 (P s) (X s) (G s) j := by
  obtain ⟨h0,h1⟩ := magnetic_linear a lin s
  exact sub_eq_zero.mp (by rw [curl_delta (a.test s),h0,h1,sub_self,zero_mul,zero_mul,sub_self])

end QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
