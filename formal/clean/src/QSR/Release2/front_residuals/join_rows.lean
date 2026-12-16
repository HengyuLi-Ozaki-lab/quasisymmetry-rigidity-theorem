import QSR.Release2.front_residuals.common_box
import QSR.Release2.front_residuals.box_labels

/-! A single compact error, one strictly subcentral threshold and one universal
coefficient for the two slice bounds. All are fixed before taking the weight large. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.FrontCoordinates.ActualChart QSR.FrontCarleman QSR.FrontCarleman.Smooth
open QSR.FrontCutoff QSR.FrontVolume MeasureTheory Metric Set Filter
open scoped Topology
open private density_pos layer_pos posg posh from QSR.Release2.front_coupling.slice_crossing

private theorem pos_slice (D : PhysicalBox) (F : Smooth) (h : ∀ x,0≤F x) (l : ℝ) :
    0≤ D.slice F l := by
  apply integral_nonneg
  intro r
  exact intervalIntegral.integral_nonneg D.period_pos.le (fun t _ => h _)

theorem common_source_crossing {Ω : Set V} {B : Field} {p ψ : Scalar} {y : V} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {sign ε cap : ℝ}
    (G : CommonBox Ω B p ψ y r H F sign ε cap) (f : Fin 3→Smooth) (v : Smooth)
    (fc : ∀ i,(f i).CS ∧ tsupport (f i).value⊆G.O∩G.D.image)
    (vc : v.CS) (vs : tsupport v.value⊆G.D.image)
    {edge : ℝ} (gap : edge<1)
    (first : let P := tagPhase G.lam ε G.R G.L
      ∃ k≥1,∃ m≥0,∀ e : Smooth,(∀ x∈G.compactImage,P x≤edge → m≤(e x)^2) →
        ∀ t : ℝ,∀ l∈Icc G.D.l₀ G.D.l₁,G.D.slice (layerDensity t P f lapSq) l≤
          k*G.D.slice (lowerDensity t P f v+density t P (square e)) l)
    (second : let P := tagPhase G.lam ε G.R G.L
      ∃ m≥0,∃ k≥0,∀ e : Smooth,(∀ x∈G.compactImage,P x≤edge → m≤(e x)^2) →
        ∀ t>0,∀ l∈Icc G.D.l₀ G.D.l₁,G.D.slice (cn (t^2)*density t P (square v)) l≤
          k*G.D.slice (lowerDensity t P f v+layerDensity t P f hessSq+density t P (square e)) l) :
    ∃ b,edge<b ∧ b<1 ∧ ∀ x,b<tagPhase G.lam ε G.R G.L x → v x=0 ∧ ∀ i,f i x=0 := by
  let P := tagPhase G.lam ε G.R G.L
  obtain ⟨A,a,M,m,ell⟩ := first
  obtain ⟨N,n,B,c,tr⟩ := second
  let b := (edge+1)/2
  have eb : edge<b := by dsimp [b]; linarith
  have bo : b<1 := by dsimp [b]; linarith
  obtain ⟨e,cs,van,amp⟩ := low_plateau P G.compact_image eb (m.trans (le_max_left M N))
  have p1 := ell e (fun x hx low => (le_max_left M N).trans (amp x hx low))
  have p2 := tr e (fun x hx low => (le_max_right M N).trans (amp x hx low))
  refine ⟨b,eb,bo,G.crossing f v e b (max A B) (c.trans (le_max_right ..)) fc vc vs cs
    (fun x nz => le_of_not_ge fun h => nz (van x h.le)) ?_⟩
  intro t ht l hl
  have pos (x : V) : 0≤lowerDensity t P f v x := add_nonneg
    (add_nonneg (layer_pos t P f square x (fun i => mul_self_nonneg (f i x)))
      (layer_pos t P f gradSq x (fun i => posg (f i) x))) (density_pos _ _ _ _ (mul_self_nonneg (v x)))
  have er (x : V) : 0≤density t P (square e) x := density_pos _ _ _ _ (mul_self_nonneg (e x))
  have he (x : V) : 0≤layerDensity t P f hessSq x := layer_pos _ _ _ _ _ (fun i => posh (f i) x)
  exact ⟨(p1 t l hl).trans (mul_le_mul_of_nonneg_right (le_max_left A B)
      (pos_slice _ _ (fun x => add_nonneg (pos x) (er x)) l)),
    (p2 t (lt_of_lt_of_le zero_lt_one (G.tp.trans ht)) l hl).trans (mul_le_mul_of_nonneg_right
      (le_max_right A B) (pos_slice _ _ (fun x => add_nonneg (add_nonneg (pos x) (he x)) (er x)) l))⟩

#print axioms common_source_crossing
end QSR.FrontResidual
