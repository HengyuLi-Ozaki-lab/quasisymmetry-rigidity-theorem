import QSR.Release2.a3_divergence.divergence_stability
import QSR.Release2.a3_divergence.divergence_product
import QSR.Release2.front_coupling.coupled_phase

/-! Simultaneous dilation and absorption for a three-component physical system
with the same scalar product principal part and fully coupled lower jets. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth MeasureTheory Set Metric Filter
open scoped Topology
open private weighted_total weighted_nonneg third_nonneg from QSR.Release2.a3_product.factor_composition
open private weighted_square_pos weighted_grad_pos weighted_hess_pos from QSR.Release2.front_coupling.coupled_phase

theorem scaled_product (A : MatrixField) (sym : Symmetric A) (y : V) (S : Smooth)
    (level : S 0=0) (reg : 0<normSq (normal S 0)) {c : ℝ} (cp : 0<c)
    (ell : ∀ ξ : V,c*normSq ξ≤principal A y ξ) :
    ∃ (lam r C T : ℝ),0<lam ∧ 0<r ∧ 0<C ∧ 1≤T ∧
      ∀ ρ : ℝ,|ρ|<r → ∀ f : Smooth,CS f → tsupport f.value⊆ball (0:V) r → ∀ t≥T,
        let φ := expScale (-lam) S
        fourthOrderEnergy t φ f≤C*weighted t φ (square (hessianOperator (rescaleMatrix A y ρ) (lap f))) := by
  obtain ⟨L,_,second⟩ := uniform_rescaled_hessian A sym y S level reg cp ell
  obtain ⟨lam,hl,lp,O,C₁,T₁,op,mem,cp₁,tp,first⟩ := laplace_above S level reg L
  obtain ⟨r,rp,C₂,T₂,cp₂,_,factor⟩ := second lam hl
  obtain ⟨a,ap,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  let b := min a r
  have ir : ball (0:V) b⊆ball 0 r := ball_subset_ball (min_le_right ..)
  have io : ball (0:V) b⊆O := (ball_subset_ball (min_le_left ..)).trans sub
  refine ⟨lam,b,C₁*C₂,max T₁ T₂,lp,lt_min ap rp,mul_pos cp₁ cp₂,tp.trans (le_max_left ..),?_⟩
  intro ρ hr f hf supp t ht
  have h1 := (le_max_left T₁ T₂).trans ht
  have cs : CS (lap f) := CS_total fun i => CS_D (CS_D hf i) i
  exact compose_at_test _ f (ball 0 b) _ (zero_lt_one.trans_le (tp.trans h1)) cp₁.le hf supp
    (fun z cz zs => first z cz (zs.trans io) t h1)
    (factor ρ (hr.trans_le (min_le_right ..)) (lap f) cs ((lap_support f).trans (supp.trans ir))
      t ((le_max_right ..).trans ht))

def jets (f : Smooth) := square f+gradSq f+hessSq f+thirdSq f

private theorem jets_cs {f : Smooth} (c : CS f) : CS (jets f) :=
  CS_add (CS_add (CS_add (CS_mul_right c) (grad_cs c)) (hessian_cs c)) (CS_total fun i => hessian_cs (CS_D c i))

private theorem w_add (t : ℝ) (φ f g : Smooth) (fc : CS f) (gc : CS g) :
    weighted t φ (f+g)=weighted t φ f+weighted t φ g := by
  let W := square (expScale t φ)
  have d : W*(f+g)=W*f+W*g := by
    apply (Smooth.mk.injEq ..).mpr
    funext x
    change W x*(f x+g x)=W x*f x+W x*g x
    ring
  change FrontCarleman.integral (W*(f+g))=_
  rw [d,int_add (CS_mul_left fc) (CS_mul_left gc)]
  rfl

private theorem jet_energies (t : ℝ) (φ f : Smooth) (fc : CS f) (ht : 1≤t) :
    weighted t φ (square f)≤weighted t φ (jets f) ∧ weighted t φ (jets f)≤fourthOrderEnergy t φ f := by
  have gc := grad_cs fc
  have hc := hessian_cs fc
  have tc : CS (thirdSq f) := CS_total fun i => hessian_cs (CS_D fc i)
  have sc : CS (square f) := CS_mul_right fc
  simp only [jets,fourthOrderEnergy,w_add t φ _ _ (CS_add (CS_add sc gc) hc) tc,w_add t φ _ _ (CS_add sc gc) hc,
    w_add t φ _ _ sc gc]
  have g := weighted_grad_pos t φ f
  have h := weighted_hess_pos t φ f
  have s := weighted_square_pos t φ f
  have v := weighted_nonneg (τ:=t) (φ:=φ) (z:=thirdSq f) (third_nonneg f)
  exact ⟨by linarith,by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=6)) s,
    mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=4)) g,mul_le_mul_of_nonneg_right (one_le_pow₀ ht (n:=2)) h]⟩

/-- A single small squared coefficient controls the whole matrix of couplings.
The compact residual e may be supported anywhere below the indicated weight. -/
theorem system_high_zero (φ : Smooth) (f G : Fin 3→Smooth) (e : Smooth)
    (fc : ∀ i,CS (f i)) (gc : ∀ i,CS (G i)) (ec : CS e) {C T k b : ℝ}
    (cp : 0<C) (small : C*k<1) (low : ∀ x,e x≠0 → φ x≤b)
    (bound : ∀ x, (∑ i,(G i x)^2)≤k*(∑ i,jets (f i) x)+(e x)^2)
    (estimate : ∀ t≥T,∀ i,fourthOrderEnergy t φ (f i)≤C*weighted t φ (square (G i))) :
    ∀ x,b<φ x → ∀ i,f i x=0 := by
  have sumphi (t : ℝ) (ht : 1≤t) (tt : T≤t) (i : Fin 3) :
      weighted t φ (square (f i))≤(C/(1-C*k))*weighted t φ (square e) := by
    let W := square (expScale t φ)
    let J := total fun i => jets (f i)
    let F := total fun i => square (G i)
    have jc : CS J := CS_total fun i => jets_cs (fc i)
    have sc : CS F := CS_total fun i => CS_mul_right (gc i)
    have integrated := int_mono (a:=W*F) (b:=cn k*(W*J)+W*square e) (CS_mul_left sc)
      (CS_add (CS_mul_left (CS_mul_left jc)) (CS_mul_left (CS_mul_right ec))) (fun x => by
        simp only [F,J,total_val,add_val,mul_val,cn_val,square]
        have h := mul_le_mul_of_nonneg_left (bound x) (show 0≤W x from mul_self_nonneg _)
        simp only [pow_two] at h ⊢
        linarith only [h])
    rw [int_add (a:=cn k*(W*J)) (b:=W*square e) (CS_mul_left (CS_mul_left jc)) (CS_mul_left (CS_mul_right ec)),int_scale] at integrated
    change weighted t φ F≤k*weighted t φ J+weighted t φ (square e) at integrated
    dsimp only [F,J] at integrated
    rw [weighted_total t φ (fun i => square (G i)) (fun i => CS_mul_right (gc i)),weighted_total t φ (fun i => jets (f i)) (fun i => jets_cs (fc i))] at integrated
    have ens := Finset.sum_le_sum (s:=Finset.univ) fun (j : Fin 3) _ => (jet_energies t φ _ (fc j) ht).2.trans (estimate t tt j)
    rw [←Finset.mul_sum] at ens
    have cut := mul_le_mul_of_nonneg_left integrated cp.le
    have each := (jet_energies t φ _ (fc i) ht).1.trans (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => weighted t φ (jets (f j)))
      (fun j _ => (weighted_square_pos t φ _).trans (jet_energies t φ _ (fc j) ht).1) (Finset.mem_univ i))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0<1-C*k)]
    nlinarith only [cut,ens,mul_le_mul_of_nonneg_right each (by linarith : 0≤1-C*k)]
  intro x high i
  apply QSR.TokamakInterfaceGap.zero_above_cutoff (w:=(f i).value) (φ:=φ.value)
    (C:=C/(1-C*k)*(∫ z,(e z)^2)) (f i).regular.continuous.continuousAt φ.regular.continuous.continuousAt high
  intro M
  let t := max M (max 1 T)
  have h1 : 1≤t := (le_max_left ..).trans (le_max_right ..)
  have hT : T≤t := (le_max_right ..).trans (le_max_right ..)
  have rem := QSR.TokamakInterfaceGap.compact_error_below_cutoff e.regular.continuous ec
    (fun _ _ => φ.regular.continuous.continuousAt) low (zero_le_one.trans h1)
  rw [←weighted_square] at rem
  refine ⟨t,le_max_left ..,QSR.TokamakInterfaceGap.compact_weight_integrable (f i).regular.continuous (fc i)
    (fun _ _ => φ.regular.continuous.continuousAt) t,?_⟩
  rw [←weighted_square,mul_assoc]
  exact (sumphi t h1 hT i).trans (mul_le_mul_of_nonneg_left rem (div_nonneg cp.le (by linarith)))

#print axioms scaled_product
#print axioms system_high_zero
end QSR.Divergence
