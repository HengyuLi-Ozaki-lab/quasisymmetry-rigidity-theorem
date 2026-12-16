import DiskFinish

/-! A smooth plane germ with the prescribed quadratic part and an actual
smooth quadratic factorization has an exact Morse parametrisation tangent
to the identity. We invert on a single open neighbourhood. -/
noncomputable section
namespace QSR.Integration.Plate
open QSR.Target QSR.Projection.Gauged.Taylor Filter
open scoped ContDiff Topology

theorem invert_tangent {P : Plane → Plane}
    (sm : ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ P z)
    (orig : P 0 = 0) (dp : HasFDerivAt P (ContinuousLinearMap.id ℝ Plane) 0) :
    ∃ S : Plane → Plane, (∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ S z) ∧
      S 0 = 0 ∧ HasFDerivAt S (ContinuousLinearMap.id ℝ Plane) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Plane), P (S z) = z := by
  let e := ContinuousLinearEquiv.refl ℝ Plane
  have de : HasFDerivAt P e.toContinuousLinearMap 0 := dp
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have s := sm.self_of_nhds
  let S := s.localInverse de one
  have strict := s.hasStrictFDerivAt' de one
  have mark : S (P 0) = 0 := s.localInverse_apply_image de one
  have st : ContDiffAt ℝ ∞ S (P 0) := s.to_localInverse de one
  have ds : HasFDerivAt S (ContinuousLinearMap.id ℝ Plane) (P 0) :=
    strict.to_localInverse.hasFDerivAt
  have left : S ∘ P =ᶠ[𝓝 (0 : Plane)] id := strict.eventually_left_inverse
  have right : P ∘ S =ᶠ[𝓝 (P 0)] id := strict.eventually_right_inverse
  rw [orig] at mark st ds right
  obtain ⟨r,hr,sr⟩ := tokamak_normal_inverse_smooth_disk mark sm (st.of_le one) left right
  exact ⟨S,Metric.mem_nhds_iff.mpr ⟨r,hr,fun z hz => sr z hz⟩,mark,ds,right⟩

private theorem square_eq {x y a b A B C : ℝ} (an : a ≠ 0) (bn : b ≠ 0)
    (nn : A ≠ 0) (p : 0 < A/b) (q : 0 < (C-B^2/A)/a) :
    A*x^2 + 2*B*x*y + C*y^2 =
      b*(√(A/b)*(x+B/A*y))^2 + a*(√((C-B^2/A)/a)*y)^2 := by
  rw [mul_pow,Real.sq_sqrt p.le,mul_pow (√((C-B^2/A)/a)),Real.sq_sqrt q.le]
  field_simp
  ring

theorem square_param {f A B C : Plane → ℝ} {a b : ℝ}
    (ab : 0 < a*b) (sa : smooth A) (sb : smooth B) (sc : smooth C)
    (za : A 0 = b) (zb : B 0 = 0) (zc : C 0 = a)
    (fact : ∀ᶠ z : Plane in 𝓝 0, 2*f z = A z*z.1^2 + 2*B z*z.1*z.2 + C z*z.2^2) :
    ∃ S : Plane → Plane, (∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ S z) ∧
      S 0 = 0 ∧ HasFDerivAt S (ContinuousLinearMap.id ℝ Plane) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Plane), f (S z) = quad a b z := by
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp ab.ne'
  let l := fun z => A z / b
  let r := fun z => (C z - B z ^ 2/A z)/a
  let v := fun z => B z/A z
  have lz : l 0 = 1 := by simp [l,za,bn]
  have rz : r 0 = 1 := by simp [r,zb,zc,an]
  have vz : v 0 = 0 := by simp [v,zb]
  have nn := sa.self_of_nhds.continuousAt.eventually_ne (za ▸ bn : A 0 ≠ 0)
  have lr : ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ r z ∧
      ContDiffAt ℝ ∞ v z := by
    filter_upwards [sa,sb,sc,nn] with z x y t n
    exact ⟨x.div_const _,(t.sub ((y.pow 2).div x n)).div_const _,y.div x n⟩
  have lp := continuousAt_const.eventually_lt lr.self_of_nhds.1.continuousAt
    (show (0:ℝ) < l 0 by rw [lz]; exact one_pos)
  have rp := continuousAt_const.eventually_lt lr.self_of_nhds.2.1.continuousAt
    (show (0:ℝ) < r 0 by rw [rz]; exact one_pos)
  let P := fun z : Plane => (√(l z)*(z.1+v z*z.2),√(r z)*z.2)
  have sp : ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ P z := by
    filter_upwards [lr,lp,rp] with z h u w
    exact ((h.1.sqrt u.ne').mul (contDiffAt_fst.add (h.2.2.mul contDiffAt_snd))).prodMk
      ((h.2.1.sqrt w.ne').mul contDiffAt_snd)
  have dp : HasFDerivAt P (ContinuousLinearMap.id ℝ Plane) 0 := by
    obtain ⟨x,y,t⟩ := lr.self_of_nhds
    have dx := ((x.sqrt lp.self_of_nhds.ne').differentiableAt (by simp)).hasFDerivAt
    have dy := ((y.sqrt rp.self_of_nhds.ne').differentiableAt (by simp)).hasFDerivAt
    have dt := (t.differentiableAt (by simp)).hasFDerivAt
    have der := (dx.mul (hasFDerivAt_fst.add (dt.mul hasFDerivAt_snd))).prodMk
      (dy.mul hasFDerivAt_snd)
    simpa only [P,Prod.fst_zero,Prod.snd_zero,lz,rz,vz,Real.sqrt_one,one_smul,zero_smul,
      zero_mul,add_zero,ContinuousLinearMap.fst_prod_snd] using der
  obtain ⟨S,ss,sz,ds,rt⟩ := invert_tangent sp (by simp [P]) dp
  refine ⟨S,ss,sz,ds,?_⟩
  have eq : ∀ᶠ z : Plane in 𝓝 0, f z = quad a b (P z) := by
    filter_upwards [fact,nn,lp,rp] with z hf hn hl hr
    apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [mul_comm, hf]
    exact square_eq an bn hn hl hr
  have ts : Tendsto S (𝓝 0) (𝓝 0) := by simpa only [sz] using ds.continuousAt.tendsto
  filter_upwards [ts.eventually eq,rt] with z h e
  exact h.trans (congrArg (quad a b) e)

end QSR.Integration.Plate
