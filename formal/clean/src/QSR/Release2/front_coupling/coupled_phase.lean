import QSR.Release2.front_coupling.common_phase
import QSR.Release2.ma.t2_interface_gap

/-! Absorption on the same physical weight, with the true elliptic estimate
proved for all test functions independently of the angular source. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth MeasureTheory Set Filter
open scoped ContDiff Topology

theorem coupled_absorption {t A X₀ X₁ X₂ V₀ R : ℝ}
    (a : 1≤A) (large : 8*A^2≤t) (x0 : 0≤X₀) (x1 : 0≤X₁) (x2 : 0≤X₂) (r0 : 0≤R)
    (lap : t^3*X₀+t*X₁+t⁻¹*X₂≤A*(X₀+X₁+V₀+R))
    (ang : t^2*V₀≤A*(X₀+X₁+X₂+V₀+R)) :
    V₀≤R ∧ t^3*X₀+t*X₁+t⁻¹*X₂≤4*A*R := by
  have ap : 0<A := by linarith
  have tl : 2*A≤t := by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr a)]
  have t1 : 1≤t := by linarith
  have tp : 0<t := by linarith
  let E := t^3*X₀+t*X₁+t⁻¹*X₂
  have prod : t*t⁻¹=1 := mul_inv_cancel₀ tp.ne'
  have order : t≤t^3 := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr t1) (show 0≤t+1 by positivity)) tp.le]
  have E1 : t*(X₀+X₁)≤E := by
    dsimp [E]; nlinarith only [mul_le_mul_of_nonneg_right order x0,mul_nonneg (inv_nonneg.mpr tp.le) x2]
  have E2 : X₀+X₁+X₂≤t*E := by
    have one : 1≤t^2 := by nlinarith [sq_nonneg (t-1)]
    have four : 1≤t^4 := by nlinarith [sq_nonneg (t^2-1)]
    dsimp [E]; nlinarith only [mul_le_mul_of_nonneg_right one x1,mul_le_mul_of_nonneg_right four x0,
      congrArg (fun q : ℝ => q*X₂) prod]
  have half : 2*A*(X₀+X₁)≤E := (mul_le_mul_of_nonneg_right tl (add_nonneg x0 x1)).trans E1
  have elim : E≤2*A*(V₀+R) := by change E≤_ at lap; linarith only [half,lap]
  have v : V₀≤R := by
    by_contra! no
    have vp : 0<V₀ := lt_of_le_of_lt r0 no
    have cap : E≤4*A*V₀ := by nlinarith only [elim,mul_le_mul_of_nonneg_left no.le ap.le]
    have bound : t^2*V₀≤4*A^2*t*V₀+2*A*V₀ := by
      nlinarith only [ang,mul_le_mul_of_nonneg_left E2 ap.le,mul_le_mul_of_nonneg_left cap (mul_nonneg ap.le tp.le),
        mul_le_mul_of_nonneg_left no.le ap.le]
    have runaway : 4*A^2*t+2*A<t^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right large tp.le,mul_le_mul_of_nonneg_right t1 (show 0≤4*A^2 by positivity),
        mul_nonneg ap.le (sub_nonneg.mpr a),a]
    nlinarith only [bound,mul_lt_mul_of_pos_right runaway vp]
  refine ⟨v,?_⟩
  change E≤_
  nlinarith only [elim,mul_le_mul_of_nonneg_left v ap.le]

theorem weighted_square (t : ℝ) (p f : Smooth) :
    weighted t p (square f)=∫ x,(Real.exp (t*p x)*f x)^2 := by
  apply integral_congr_ae (ae_of_all _ (fun x => ?_))
  change Real.exp (t*p x)*Real.exp (t*p x)*(f x*f x)=_
  ring

private theorem weighted_square_pos (t : ℝ) (p f : Smooth) : 0≤weighted t p (square f) := by
  rw [weighted_square]; exact integral_nonneg (fun _ => sq_nonneg _)
private theorem weighted_grad_pos (t : ℝ) (p f : Smooth) : 0≤weighted t p (gradSq f) :=
  integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (by
    simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
private theorem weighted_hess_pos (t : ℝ) (p f : Smooth) : 0≤weighted t p (hessSq f) :=
  integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (by
    simp only [hessSq,total_val,square,mul_val]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

def layer (t : ℝ) (p : Smooth) (f : Fin 3 → Smooth) (g : Smooth → Smooth) : ℝ := ∑ i,weighted t p (g (f i))
def lapSq (u : Smooth) : Smooth := square (lap u)

/-- Under the two integrated source bounds, the high-weight region is a genuine open zero
set for the three elliptic components and the localized transport scalar. The estimates
on those sources are the two remaining inputs and are displayed with separate constants. -/
theorem common_phase_zero {p : Smooth} {f : Fin 3→Smooth} {v : Smooth}
    (hf : ∀ i, CS (f i)) (hv : CS v) {A T b : ℝ} (ap : 1≤A)
    (elliptic : ∀ t≥T, t^3*layer t p f square+t*layer t p f gradSq+t⁻¹*layer t p f hessSq≤
        A*layer t p f lapSq)
    (sourceL : ∀ t≥T, A*layer t p f lapSq≤A^2*(layer t p f square+layer t p f gradSq+
        weighted t p (square v)+Real.exp (2*t*b)))
    (sourceT : ∀ t≥T, t^2*weighted t p (square v)≤A^2*(layer t p f square+layer t p f gradSq+
        layer t p f hessSq+weighted t p (square v)+Real.exp (2*t*b))) :
    ∀ x, b<p x → v x=0 ∧ ∀ i, f i x=0 := by
  have a2 : 1≤A^2 := by nlinarith [sq_nonneg (A-1)]
  have ready (M : ℝ) : ∃ t≥M, T≤t ∧ 1≤t ∧ 8*(A^2)^2≤t := by
    refine ⟨max (max M T) (max 1 (8*(A^2)^2)),(le_max_left M T).trans (le_max_left _ _),?_⟩
    exact ⟨(le_max_right M T).trans (le_max_left _ _),(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have obs (t) (ht : T≤t) (h1 : 1≤t) (lg : 8*(A^2)^2≤t) :
      weighted t p (square v)≤Real.exp (2*t*b) ∧ ∀ i, weighted t p (square (f i))≤4*A^2*Real.exp (2*t*b) := by
    have nz := fun i => weighted_square_pos t p (f i)
    have g0 : 0≤layer t p f square := Finset.sum_nonneg fun i _ => nz i
    have g1 : 0≤layer t p f gradSq := Finset.sum_nonneg fun i _ => weighted_grad_pos t p (f i)
    have g2 : 0≤layer t p f hessSq := Finset.sum_nonneg fun i _ => weighted_hess_pos t p (f i)
    obtain ⟨vbound,ubound⟩ := coupled_absorption a2 lg g0 g1 g2 (Real.exp_pos _).le
      ((elliptic t ht).trans (sourceL t ht)) (sourceT t ht)
    refine ⟨vbound,fun i => ?_⟩
    have each : weighted t p (square (f i))≤layer t p f square := Finset.single_le_sum (fun j _ => nz j) (Finset.mem_univ i)
    have tp : 0<t := by linarith
    have cube : 1≤t^3 := (one_le_pow₀ h1)
    nlinarith only [each,mul_le_mul_of_nonneg_right cube g0,ubound,mul_nonneg tp.le g1,
      mul_nonneg (inv_nonneg.mpr tp.le) g2]
  intro x gap
  have conclude (u : Smooth) (hu : CS u) (C : ℝ) (small : ∀ t≥T, 1≤t → 8*(A^2)^2≤t →
      weighted t p (square u)≤C*Real.exp (2*t*b)) : u x=0 := by
    apply QSR.TokamakInterfaceGap.zero_above_cutoff (w:=u.value) (φ:=p.value) (C:=C) u.regular.continuous.continuousAt p.regular.continuous.continuousAt gap
    intro M
    obtain ⟨t,hm,ht,t1,t2⟩ := ready M
    refine ⟨t,hm,QSR.TokamakInterfaceGap.compact_weight_integrable u.regular.continuous hu (fun _ _ => p.regular.continuous.continuousAt) _,?_⟩
    simpa only [weighted_square] using small t ht t1 t2
  exact ⟨conclude v hv 1 (fun t ht h1 lg => by simpa only [one_mul] using (obs t ht h1 lg).1),
    fun i => conclude (f i) (hf i) (4*A^2) (fun t ht h1 lg => (obs t ht h1 lg).2 i)⟩

/-- Original Cartesian Laplacians appear in the hypotheses. Their common-phase
three-order estimate is constructed internally, simultaneously for all tests. -/
theorem compact_tag_crossing (s : Smooth) {K₀ : Set V} (ne : K₀.Nonempty)
    (comp : IsCompact K₀) (level : ∀ x∈K₀, s x=0) (reg : ∀ x∈K₀, 0<gradSq s x) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ), 0<lam ∧ IsOpen O ∧ K₀⊆O ∧ 1≤C ∧ 1≤T ∧
      ∀ (f : Fin 3→Smooth) (v : Smooth), (∀ i, CS (f i)) → CS v →
        (∀ i, tsupport (f i).value⊆O) → ∀ A≥C, ∀ b : ℝ,
        let p := expScale (-lam) s
        (∀ t≥T, layer t p f lapSq≤A*(layer t p f square+layer t p f gradSq+
            weighted t p (square v)+Real.exp (2*t*b))) →
        (∀ t≥T, t^2*weighted t p (square v)≤A^2*(layer t p f square+layer t p f gradSq+
            layer t p f hessSq+weighted t p (square v)+Real.exp (2*t*b))) →
        ∀ x, b<p x → v x=0 ∧ ∀ i, f i x=0 := by
  obtain ⟨lam,O,C,T,lp,op,inc,_,tp,_,ell⟩ := common_physical_phase s ne comp level reg
  refine ⟨lam,O,max 1 C,T,lp,op,inc,le_max_left _ _,tp,?_⟩
  intro f v hf hv supp A size b p sl st
  have ap : 1≤A := (le_max_left _ _).trans size
  have cn : C≤A := (le_max_right _ _).trans size
  apply common_phase_zero hf hv ap _ _ st
  · intro t h
    have point (i) := ell (f i) (hf i) (supp i) t h
    change ∀ i, t^3*weighted t p (square (f i))+t*weighted t p (gradSq (f i))+t⁻¹*weighted t p (hessSq (f i))≤
        C*weighted t p (lapSq (f i)) at point
    have group := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
    have nz : 0≤layer t p f lapSq := Finset.sum_nonneg fun i _ => weighted_square_pos t p (lap (f i))
    apply le_trans _ (mul_le_mul_of_nonneg_right cn nz)
    simpa only [layer,Finset.sum_add_distrib,←Finset.mul_sum] using group
  · intro t ht
    simpa only [pow_two,←mul_assoc] using mul_le_mul_of_nonneg_left (sl t ht) (show 0≤A by linarith)

#print axioms compact_tag_crossing
#print axioms coupled_absorption
#print axioms common_phase_zero
end QSR.FrontCarleman
