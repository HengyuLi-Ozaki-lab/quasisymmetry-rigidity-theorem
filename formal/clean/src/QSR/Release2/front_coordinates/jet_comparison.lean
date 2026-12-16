import QSR.Release2.front_coordinates.invariant_periodic
import QSR.Release2.base.t1_second_order_norms
import QSR.Release2.front_coordinates.physical_crossing
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontInvariant
open T1SecondOrderNorms Set Metric Filter
open scoped Topology ContDiff

def jetTotal {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A→B) (q : A) := ∑ j : Fin 3,‖iteratedFDeriv ℝ j.val f q‖

theorem compare_jets {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b : ℝ} (br : b<r) :
    ∃ C≥1, ∀ f : Smooth,∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b,
      let E := periodicPosition F H
      (∀ j : Fin 3, ‖iteratedFDeriv ℝ j.val (f.value ∘ E) q‖^2≤C*∑ k : Fin 3,coordinateSquare k f (E q)) ∧
      ‖fderiv ℝ f.value (E q)‖≤C*‖fderiv ℝ (f.value ∘ E) q‖ := by
  let K := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b
  let O := (univ : Set ℝ) ×ˢ ball (0:ℝ×ℝ) r
  let E := periodicPosition F H
  have op : IsOpen O := isOpen_univ.prod isOpen_ball
  have inc : K⊆O := prod_mono (subset_univ _) (closedBall_subset_ball br)
  have smooth (q : Cyl) (hq : q∈O) : ContDiffAt ℝ ∞ E q := (ch.periodic_fields dom eq qs hq.2).2.1
  have inv (q : Cyl) (hq : q∈O) : (fderiv ℝ E q).IsInvertible :=
    (actual_rotation_components (a:=0) (o:=0) dom eq qs ch hq.2).1
  let bound := fun q => jetTotal E q+‖(fderiv ℝ E q).inverse‖
  have c : ContinuousOn bound K := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.add
    · have item (i : ℕ) : ContinuousAt (fun z => ‖iteratedFDeriv ℝ i E z‖) q :=
        ((smooth q (inc hq)).iteratedFDeriv_right (i:=i) (m:=0) (by rw [zero_add]; exact WithTop.coe_le_coe.mpr le_top)).continuousAt.norm
      change ContinuousAt (fun z => ∑ j : Fin 3,‖iteratedFDeriv ℝ j.val E z‖) q
      simp only [Fin.sum_univ_three]
      exact ((item 0).add (item 1)).add (item 2)
    · exact ((inv q (inc hq)).contDiffAt_map_inverse.comp q
        ((smooth q (inc hq)).fderiv_right (m:=∞) (by simp))).continuousAt.norm
  obtain ⟨N,cap⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:ℝ×ℝ) b)).exists_bound_of_continuousOn c
  let M := max 1 N
  have mp : 1≤M := le_max_left .. 
  let C := max M (108*M^4)
  refine ⟨C,mp.trans (le_max_left ..),?_⟩
  intro f q hq E'
  have cq : bound q≤M := (le_abs_self (bound q)).trans ((cap q hq).trans (le_max_right 1 N))
  have nz : 0≤jetTotal E q := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have dmax : ‖(fderiv ℝ E q).inverse‖≤M := (le_add_of_nonneg_left nz).trans cq
  have ef (n : ℕ) (hn : n≤2) : ‖iteratedFDeriv ℝ n E q‖≤M := by
    have k : n<3 := by omega
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin 3 => ‖iteratedFDeriv ℝ i.val E q‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ (⟨n,k⟩:Fin 3))
    exact h.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans cq)
  have sqs : (jetTotal f.value (E q))^2≤27*∑ k : Fin 3,coordinateSquare k f (E q) := by
    have ca := sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Fin 3))) (f:=fun j => ‖iteratedFDeriv ℝ j.val f.value (E q)‖)
    have cb := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ => frechet_square_le_coordinates f.regular (E q) i)
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at ca
    rw [←Finset.mul_sum] at cb
    dsimp only [jetTotal]
    linarith only [ca,cb]
  constructor
  · intro i
    have ie : i.val≤2 := by omega
    have z := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (g:=f.value) (f:=E) (n:=i.val)
      (s:=O) (t:=univ) (x:=q) f.regular.contDiffOn (fun p h => (smooth p h).contDiffWithinAt)
      (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ op.uniqueDiffOn (fun _ _ => mem_univ _) (inc hq)
      (C:=jetTotal f.value (E q)) (D:=M) (fun n hn => by
        rw [iteratedFDerivWithin_univ]
        have k : n<3 := by omega
        exact Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin 3 => ‖iteratedFDeriv ℝ j.val f.value (E q)‖)
          (fun j _ => norm_nonneg _) (Finset.mem_univ (⟨n,k⟩:Fin 3)))
      (fun n one hn => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn ((smooth q (inc hq)).of_le (WithTop.coe_le_coe.mpr le_top)) (inc hq)]
        exact (ef n (hn.trans ie)).trans (le_self_pow₀ mp (by omega)))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn ((f.regular.contDiffAt.comp q (smooth q (inc hq))).of_le (WithTop.coe_le_coe.mpr le_top)) (inc hq)] at z
    have fact : (i.val.factorial:ℝ)≤2 := by fin_cases i <;> norm_num
    have jpos : 0≤jetTotal f.value (E q) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have bd := (mul_le_mul (mul_le_mul_of_nonneg_right fact jpos) (pow_le_pow_right₀ mp ie)
      (pow_nonneg (zero_le_one.trans mp) _) (by positivity))
    have big := pow_le_pow_left₀ (norm_nonneg _) (z.trans bd) 2
    have cp : 0≤∑ k : Fin 3,coordinateSquare k f (E q) := by nlinarith [sq_nonneg (jetTotal f.value (E q))]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right M (108*M^4)) cp)
    change ‖iteratedFDeriv ℝ i.val (f.value ∘ E) q‖^2≤_
    nlinarith only [big,mul_le_mul_of_nonneg_right sqs (show 0≤4*M^4 by positivity)]
  · have A := f.regular.differentiable (by simp) (E q)
    have d := fderiv_comp q A ((smooth q (inc hq)).differentiableAt (by simp))
    have h : (fderiv ℝ (f.value ∘ E) q).comp (fderiv ℝ E q).inverse=fderiv ℝ f.value (E q) := by
      ext v
      simp only [d,ContinuousLinearMap.comp_apply]
      rw [show fderiv ℝ E q ((fderiv ℝ E q).inverse v)=v from ((inv q (inc hq)).inverse_apply_eq.mp rfl).symm]
    change ‖fderiv ℝ f.value (E q)‖≤C*‖fderiv ℝ (f.value ∘ E) q‖
    rw [←h]
    exact ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left (dmax.trans (le_max_left ..)) (norm_nonneg _))).trans_eq (mul_comm ..)

#print axioms compare_jets
end QSR.FrontCoordinates.ActualChart
