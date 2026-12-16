import DCOriginal

/-! Converting the actual compactly supported estimate to the shifted
physical weight, paying a single uniform constant for all cutoff terms. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet QSR.Target QSR.Weighted
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

variable {L : Set V} {U : Target.Field} {p χ q f : Smooth} {t b : ℝ}
def factor (t b : ℝ) := Real.exp (-(2*t*b))
def tag (q : Smooth) (b : ℝ) (x : V) := 2*(q x-b)

theorem factor_pos (t b : ℝ) : 0 < factor t b := Real.exp_pos _

theorem shift_identity (q : Smooth) (b t : ℝ) (x : V) (z : ℝ) :
    factor t b * (expScale t q x * z)^2 = Real.exp (t*tag q b x) * z^2 := by
  change factor t b * (Real.exp (t*q x) * z)^2 = _
  rw [mul_pow,← mul_assoc,factor,← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  unfold tag
  push_cast
  ring

theorem mass_local (hf : Small L f) (q : Smooth) (t : ℝ) :
    mass t q f = ∫ x in L, val t q f x := by
  rw [mass_eq]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have z : f x=0 := by_contra fun m => hx (hf (subset_tsupport _ m))
  simp [val,z]

theorem Cut.amplitude (c : Cut L U χ q b) (k : IsCompact L)
    (int : IntegrableOn (density (tag q b) χ.value (fun x => ‖U x‖) t) L volume) :
    energy volume L (tag q b) χ.value (fun x => ‖U x‖) t ≤
      factor t b * sumMass t q c.test := by
  have it (i : Idx) : IntegrableOn (val t q (c.test i)) L volume :=
    (val_int _ _ ((c.small i).cs k)).integrableOn
  unfold energy sumMass
  simp_rw [fun i => mass_local (c.small i) q t]
  rw [← integral_finset_sum _ (fun i _ => it i),← integral_const_mul]
  apply setIntegral_mono_on int ((integrable_finset_sum _ (fun i _ => it i)).const_mul _) k.measurableSet
  intro x _
  have w : ‖U x‖^2 ≤ ∑ i : Idx,(U x i)^2 := by
    have h : 0 ≤ ∑ i : Idx,(U x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    apply (Real.le_sqrt (norm_nonneg _) h).mp
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) h).mpr
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f:=fun i => (U x i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  simp only [Finset.mul_sum,val,shift_identity,Weighted.density]
  change _ ≤ ∑ i,Real.exp (t*tag q b x)*(χ x*U x i)^2
  simpa only [Finset.mul_sum,mul_pow,mul_assoc] using
    mul_le_mul_of_nonneg_left w (mul_nonneg (Real.exp_pos (t*tag q b x)).le (sq_nonneg (χ x)))

theorem Cut.rhs_mass (c : Cut L U χ q b) (k : IsCompact L) (ht : 0 ≤ t)
    (int : IntegrableOn (density (tag q b) χ.value (Source.size U) t) L volume) (i j : Idx) :
    factor t b * mass t q (rhs c.test j i) ≤
      energy volume L (tag q b) χ.value (Source.size U) t + mass 0 q (rhs c.test j i) := by
  have s := small_rhs c.small j i
  have u := s.cs k
  rw [mass_local s, mass_local s q 0, energy, ← integral_const_mul,
    ← integral_add int (val_int _ _ u).integrableOn]
  apply setIntegral_mono_on ((val_int _ _ u).integrableOn.const_mul _)
    (int.add (val_int _ _ u).integrableOn) k.measurableSet
  intro x hx
  rw [val,shift_identity]
  have v : val 0 q (rhs c.test j i) x = (rhs c.test j i x)^2 := by
    simp [val,expScale]
  rw [Pi.add_apply,v]
  by_cases hp : b<q x
  · apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    have e := pow_le_pow_left₀ (abs_nonneg _) (c.source hx hp i j) 2
    rw [sq_abs,mul_pow,sq_abs] at e
    unfold Weighted.density
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le
  · apply le_add_of_nonneg_of_le (density_nonneg t x)
    have le : Real.exp (t*tag q b x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht (by unfold tag; linarith))
    exact mul_le_of_le_one_left (sq_nonneg _) le

def slopeEnergy (t : ℝ) (c : Cut L U χ q b) := factor t b * fieldMass t q c.test

theorem Cut.force (c : Cut L U χ q b) (k : IsCompact L) (ht : 0 ≤ t)
    (int : IntegrableOn (density (tag q b) χ.value (Source.size U) t) L volume) :
    factor t b * forces t q c.test ≤
      9*energy volume L (tag q b) χ.value (Source.size U) t + forces 0 q c.test := by
  have zz := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => c.rhs_mass k ht int i j))
  simp only [forces,sumMass,Fin.sum_univ_three] at zz ⊢
  linarith only [zz]

theorem Cut.coupled (c : Cut L U χ q b) (k : IsCompact L) {A T : ℝ} (ha : 0<A)
    (fb : FieldBound q L A T) :
    ∃ C : ℝ, 1≤C ∧ ∀ t ≥ max T 1,
      IntegrableOn (density (tag q b) χ.value (Source.size U) t) L volume →
      IntegrableOn (density (tag q b) χ.value (fun x => ‖U x‖) t) L volume →
      let s := energy volume L (tag q b) χ.value (Source.size U) t
      t*energy volume L (tag q b) χ.value (fun x => ‖U x‖) t ≤ C*(s+1) ∧
      slopeEnergy t c ≤ t*C*(s+1) := by
  have z : 0 ≤ forces 0 q c.test := Finset.sum_nonneg fun _ _ => sumPos ..
  let C := 1+A*(9+forces 0 q c.test)
  refine ⟨C,by unfold C; exact le_add_of_nonneg_right (by positivity),?_⟩
  intro t big hi hu s
  have tp : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1) (le_trans (le_max_right ..) big)
  have sp : 0 ≤ s := integral_nonneg (density_nonneg t)
  have d := c.force k tp hi
  have b₁ : A*(factor t b*forces t q c.test) ≤ C*(s+1) := by
    apply (mul_le_mul_of_nonneg_left d ha.le).trans
    change A*(9*s+forces 0 q c.test) ≤ _
    unfold C
    nlinarith only [mul_nonneg ha.le (mul_nonneg z sp),sp,ha,z,mul_nonneg ha.le z]
  obtain ⟨u,v⟩ := fb c.test c.small t (le_trans (le_max_left ..) big)
  have ep := (factor_pos t b).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (c.amplitude k hu) tp,
      mul_le_mul_of_nonneg_left u ep,b₁]
  · unfold slopeEnergy
    linarith only [mul_le_mul_of_nonneg_left v ep,mul_le_mul_of_nonneg_left b₁ tp]

end QSR.DC
