import DCShift
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1200000
variable {K : Set V} {f g p : Smooth} {i : Idx} {t h r : ℝ}

def Stable (t h : ℝ) (p : Smooth) (K : Set V) : Prop :=
  ∀ x y : V, y ∈ K → dist x y ≤ h → t*p x ≤ t*p y + 1/2

theorem Stable.mono {L : Set V} (z : Stable t h p K) (sub : L ⊆ K) :
    Stable t h p L := fun x y a => z x y (sub a)

theorem Stable.compare (z : Stable t h p K) (hf : Small K f)
    (x y : V) (d : dist x y ≤ h) :
    (expScale t p x * f y)^2 ≤ 4*val t p f y := by
  by_cases e : f y = 0
  · simp [val,e]
  have sc : expScale t p x ≤ 2*expScale t p y := by
    have a := Real.exp_le_exp.mpr (z x y (hf (subset_tsupport _ e)) d)
    rw [Real.exp_add,mul_comm (Real.exp (t*p y))] at a
    have b := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at b
    exact a.trans (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
  have a := pow_le_pow_left₀ (show 0 ≤ expScale t p x from (Real.exp_pos _).le) sc 2
  unfold val
  nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (f y))]

theorem jensen01 {v w : ℝ → ℝ} (cv : Continuous v) (cw : Continuous w)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, v s ^ 2 ≤ w s) :
    (∫ s in (0:ℝ)..1,v s)^2 ≤ ∫ s in (0:ℝ)..1,w s := by
  let m := ∫ s in (0:ℝ)..1,v s
  have d := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((continuous_const.mul cv : Continuous (fun s => 2*m*v s)).sub
        (continuous_const (y:=m^2)) |>.intervalIntegrable 0 1)
    (cw.intervalIntegrable ..) (fun s hs => by
      nlinarith only [bound s hs,sq_nonneg (v s-m)])
  rw [intervalIntegral.integral_sub ((continuous_const.mul cv).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,one_smul] at d
  change m^2 ≤ _
  change 2*m*m-m^2 ≤ _ at d
  linarith

theorem av_sq (k : IsCompact K) (hf : Small K f) (hg : CS g) (hh : 0 ≤ h)
    (i : Idx) {c : ℝ} (bd : ∀ x, val t p g x ≤
      c*(∫ s in (0:ℝ)..1,val t p f (x+jump i h s))) :
    mass t p g ≤ c*mass t p f := by
  let v := fun (x : V) (s : ℝ) => val t p f (x+jump i h s)
  let M := volume.restrict (Ioc (0:ℝ) 1)
  have hv : Continuous (Function.uncurry v) := (val_cts t p f).comp
    (show Continuous (fun z : V×ℝ => z.1+jump i h z.2) by unfold jump; fun_prop)
  have int : Integrable (Function.uncurry v) (volume.prod M) := by
    have ee : (volume : Measure V).prod M =
        ((volume : Measure V).prod volume).restrict (univ ×ˢ Ioc (0:ℝ) 1) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ:=(volume : Measure V)) (ν:=volume) univ (Ioc (0:ℝ) 1))
    rw [ee]
    let E : Set (V × ℝ) := univ ×ˢ Ioc (0:ℝ) 1
    have me : MeasurableSet E := MeasurableSet.univ.prod measurableSet_Ioc
    apply (integrable_indicator_iff me).mp
    apply (integrableOn_iff_integrable_of_support_subset (s:=cthickening h K ×ˢ Icc (0:ℝ) 1) ?_).mp
    · exact (hv.continuousOn.integrableOn_compact (k.cthickening.prod isCompact_Icc)).indicator me
    · rintro ⟨x,s⟩ hz
      by_cases em : (x,s) ∈ E
      · have hs : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self em.2
        have nz : f (x+jump i h s) ≠ 0 := by
          intro e
          apply hz
          rw [Set.indicator_of_mem em]
          simp only [Function.uncurry,v,val,e,mul_zero,ne_eq,OfNat.ofNat_ne_zero,
            not_false_eq_true,zero_pow]
        exact ⟨mem_cthickening_of_dist_le x _ h K (hf (subset_tsupport _ nz))
          (by rw [dist_self_add_right]; exact jump_norm i hh hs),hs⟩
      · exact (hz (Set.indicator_of_not_mem em _)).elim
  have hbd (x : V) : val t p g x ≤ c*(∫ s,v x s ∂M) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using bd x
  rw [mass_eq,mass_eq]
  have le := integral_mono (val_int t p hg) (int.integral_prod_left.const_mul c) hbd
  rw [integral_const_mul] at le
  change _ ≤ c * (∫ x, ∫ y, v x y ∂M) at le
  rw [integral_integral_swap (f:=v) int] at le
  have eq (s : ℝ) : (∫ x, v x s) = ∫ x, val t p f x :=
    integral_add_right_eq_self (val t p f) _
  simp_rw [eq] at le
  change _ ≤ c*(∫ _s in Ioc (0:ℝ) 1, ∫ x, val t p f x) at le
  rwa [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const,sub_zero,one_smul] at le

end QSR.DC
