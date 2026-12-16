import QSR.TokamakPhysicalRows
import QSR.TokamakTaylorProduct

/-! Extract the six physical induction equations from the Taylor coefficients of
the cylindrical divergence and of the three components of symmetric strain
contracted with the reference magnetic field. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Function Finset QSR.CircleElimination
open scoped ContDiff Topology

section
variable {U : Set Cyl} (hu : IsOpen U)
include hu

private theorem iter_add {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] (fun x => f x + g x)) (fun x => (dir v)^[n] f x + (dir v)^[n] g x) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    have move := iter_dir_congr hu ih v 1 hx
    simp only [iterate_one] at move
    rw [iterate_succ_apply', move]
    have a := ((smooth_iter hu hf v n).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    have b := ((smooth_iter hu hg v n).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    simp only [iterate_one, dir, fderiv_add a b, ContinuousLinearMap.add_apply,iterate_succ_apply']

private theorem iter_sub {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] (fun x => f x - g x)) (fun x => (dir v)^[n] f x - (dir v)^[n] g x) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x hx
    have move := iter_dir_congr hu ih v 1 hx
    simp only [iterate_one] at move
    rw [iterate_succ_apply', move]
    have a := ((smooth_iter hu hf v n).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    have b := ((smooth_iter hu hg v n).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
    simp only [iterate_one, dir, fderiv_sub a b, ContinuousLinearMap.sub_apply,iterate_succ_apply']

theorem transverseTerm_add {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (j : ℕ) (p : Plane) :
    transverseTerm j (fun x => f x + g x) φ p = transverseTerm j f φ p + transverseTerm j g φ p := by
  unfold transverseTerm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold coefficient
  rw [iter_dir_congr hu (iter_add hu hf hg ey (j-i)) ex i hm,
    iter_add hu (smooth_iter hu hf ey (j-i)) (smooth_iter hu hg ey (j-i)) ex i hm]
  dsimp only
  ring

theorem transverseTerm_sub {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (j : ℕ) (p : Plane) :
    transverseTerm j (fun x => f x - g x) φ p = transverseTerm j f φ p - transverseTerm j g φ p := by
  unfold transverseTerm
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold coefficient
  rw [iter_dir_congr hu (iter_sub hu hf hg ey (j-i)) ex i hm,
    iter_sub hu (smooth_iter hu hf ey (j-i)) (smooth_iter hu hg ey (j-i)) ex i hm]
  dsimp only
  ring
end

/-- The observed values of two successive homogeneous layers, together with
vanishing below the first layer, at one axis mark and one transverse argument. -/
private structure TwoLayers (U : Set Cyl) (n : ℕ) (φ : ℝ) (p : Plane)
    (f : Cyl → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f U
  low : ∀ i<n, transverseTerm i f φ p = 0
  first : transverseTerm n f φ p = a
  second : transverseTerm (n+1) f φ p = b

section
variable {U : Set Cyl} {n : ℕ} {φ : ℝ} {p : Plane} {f g : Cyl → ℝ} {a b c d : ℝ}
variable (hu : IsOpen U) (hm : (φ,(0,0)) ∈ U)
include hu hm

private theorem TwoLayers.add (hf : TwoLayers U n φ p f a b) (hg : TwoLayers U n φ p g c d) :
    TwoLayers U n φ p (fun q => f q + g q) (a+c) (b+d) := by
  have e := transverseTerm_add hu hf.smooth hg.smooth hm
  exact ⟨hf.smooth.add hg.smooth, fun _ hi => by simp [e,hf.low _ hi,hg.low _ hi],
    by rw [e,hf.first,hg.first], by rw [e,hf.second,hg.second]⟩

private theorem TwoLayers.sub (hf : TwoLayers U n φ p f a b) (hg : TwoLayers U n φ p g c d) :
    TwoLayers U n φ p (fun q => f q - g q) (a-c) (b-d) := by
  have e := transverseTerm_sub hu hf.smooth hg.smooth hm
  exact ⟨hf.smooth.sub hg.smooth, fun _ hi => by simp [e,hf.low _ hi,hg.low _ hi],
    by rw [e,hf.first,hg.first], by rw [e,hf.second,hg.second]⟩

private theorem TwoLayers.mulLeft (hf : TwoLayers U n φ p f a b) (hg : ContDiffOn ℝ ∞ g U) :
    TwoLayers U n φ p (fun q => g q * f q) (g (φ,(0,0))*a)
      (g (φ,(0,0))*b + transverseTerm 1 g φ p * a) := by
  have prod := transverseTerm_mul hu hg hf.smooth hm
  refine ⟨hg.mul hf.smooth, ?_, ?_, ?_⟩
  · intro i hi
    rw [prod]
    exact sum_eq_zero (fun k _ => by rw [hf.low _ (by omega),mul_zero])
  · rw [prod,sum_range_succ']
    have h : ∑ k ∈ range n, transverseTerm (k+1) g φ p * transverseTerm (n-(k+1)) f φ p = 0 :=
      sum_eq_zero (fun k hk => by have := mem_range.mp hk; rw [hf.low _ (by omega),mul_zero])
    simp only [h, zero_add, Nat.sub_zero, transverseTerm_zero_apply, hf.first]
  · rw [prod,sum_range_succ',sum_range_succ']
    have h : ∑ k ∈ range n, transverseTerm (k+1+1) g φ p *
        transverseTerm (n+1-(k+1+1)) f φ p = 0 :=
      sum_eq_zero (fun k hk => by have := mem_range.mp hk; rw [hf.low _ (by omega),mul_zero])
    simp only [h, zero_add, Nat.sub_zero, Nat.add_sub_cancel, transverseTerm_zero_apply,
      hf.first,hf.second,zero_add]
    ring
end

section
variable {U : Set Cyl} {n : ℕ} {φ : ℝ} {p : Plane} {s : Cyl → ℝ}
variable (hu : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hm : (φ,(0,0)) ∈ U) (low : ∀ i<n+1, transverseTerm i s = 0)

include hs low in
private theorem layers_value : TwoLayers U n φ p s 0 (transverseTerm (n+1) s φ p) :=
  ⟨hs, fun _ hi => congrFun (congrFun (low _ (by omega)) φ) p,
    congrFun (congrFun (low _ (by omega)) φ) p,rfl⟩

include hu hs hm low in
private theorem layers_x : TwoLayers U n φ p (dir ex s)
    (dx (transverseTerm (n+1) s φ) p) (dx (transverseTerm (n+1+1) s φ) p) := by
  refine ⟨by simpa using smooth_iter hu hs ex 1, ?_, (dx_transverseTerm_succ hu hs n hm p).symm,
    (dx_transverseTerm_succ hu hs (n+1) hm p).symm⟩
  intro i hi
  rw [← dx_transverseTerm_succ hu hs i hm, low (i+1) (by omega)]
  simp [dx]

include hu hs low in
private theorem layers_y : TwoLayers U n φ p (dir ey s)
    (dy (transverseTerm (n+1) s φ) p) (dy (transverseTerm (n+1+1) s φ) p) := by
  refine ⟨by simpa using smooth_iter hu hs ey 1, ?_, (dy_transverseTerm_succ n s φ p).symm,
    (dy_transverseTerm_succ (n+1) s φ p).symm⟩
  intro i hi
  rw [← dy_transverseTerm_succ, low (i+1) (by omega)]
  simp [dy]

include hu hs hm low in
private theorem layers_t : TwoLayers U n φ p (dir et s) 0 (dangle (transverseTerm (n+1) s) φ p) := by
  refine ⟨by simpa using smooth_iter hu hs et 1, ?_, ?_, (dangle_transverseTerm hu hs _ hm p).symm⟩
  · intro i hi
    rw [← dangle_transverseTerm hu hs i hm, low i (by omega)]
    simp [dangle]
  · rw [← dangle_transverseTerm hu hs n hm, low n (by omega)]
    simp [dangle]
end

/-- In orthonormal cylindrical components the azimuthal derivative carries the
reciprocal of the physical radius R + X. -/
def inverseRadius (R : ℝ) (q : Cyl) := (R+q.2.1)⁻¹

/-- Divergence of the actual displacement in the orthonormal cylindrical basis. -/
def cylindricalDiv (R : ℝ) (r f z : Cyl → ℝ) (q : Cyl) :=
  (dir ex r q + dir ey z q) + inverseRadius R q * (dir et f q + r q)

/-- The three scalar components of (Dξ + Dξᵀ) B in the same basis.
The diagonal strain terms retain their factor of two explicitly. -/
def cylindricalStrainX (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) :=
  br q * (dir ex r q + dir ex r q)
    + bt q * (dir ex f q + inverseRadius R q * (dir et r q - f q))
    + bz q * (dir ey r q + dir ex z q)

def cylindricalStrainT (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) :=
  br q * (dir ex f q + inverseRadius R q * (dir et r q - f q))
    + bt q * (inverseRadius R q * ((dir et f q + r q) + (dir et f q + r q)))
    + bz q * (dir ey f q + inverseRadius R q * dir et z q)

def cylindricalStrainZ (R : ℝ) (br bt bz r f z : Cyl → ℝ) (q : Cyl) :=
  br q * (dir ey r q + dir ex z q)
    + bt q * (dir ey f q + inverseRadius R q * dir et z q)
    + bz q * (dir ey z q + dir ey z q)

/-- The six observed layer equalities (one pair for each normal strain)
of the four physical scalar expressions that enter a degree-j induction step. -/
structure StrainCoefficients (R : ℝ) (br bt bz r f z : Cyl → ℝ) (j : ℕ) : Prop where
  volume : transverseTerm (j-1) (cylindricalDiv R r f z) = 0
  normalXlow : transverseTerm (j-1) (cylindricalStrainX R br bt bz r f z) = 0
  normalZlow : transverseTerm (j-1) (cylindricalStrainZ R br bt bz r f z) = 0
  angular : transverseTerm j (cylindricalStrainT R br bt bz r f z) = 0
  normalX : transverseTerm j (cylindricalStrainX R br bt bz r f z) = 0
  normalZ : transverseTerm j (cylindricalStrainZ R br bt bz r f z) = 0

section
variable {U : Set Cyl} (hu : IsOpen U) (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U)
    {R B : ℝ} (hR : ∀ q ∈ U, R+q.2.1 ≠ 0) {L : M} {b₁ : Term}
    {br bt bz r f z : Cyl → ℝ}
    (hbr : ContDiffOn ℝ ∞ br U) (hbt : ContDiffOn ℝ ∞ bt U) (hbz : ContDiffOn ℝ ∞ bz U)
    (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U) (hz : ContDiffOn ℝ ∞ z U)
    (axisField : ∀ φ : ℝ, br (φ,(0,0)) = 0 ∧ bt (φ,(0,0)) = B ∧ bz (φ,(0,0)) = 0)
    (linearField : ∀ φ p, transverseTerm 1 br φ p = linR L p ∧
      transverseTerm 1 bt φ p = b₁ φ p ∧ transverseTerm 1 bz φ p = linZ L p)

include hu axis hR hbr hbt hbz hr hf hz axisField linearField in
/-- All six degree-(n+1) scalar induction rows from the physical divergence and
three strain contractions. Only the two indicated Taylor layers of those
expressions are assumed. In particular the next tangential displacement layer
in both normal equations is the same Taylor polynomial of the actual f. -/
theorem sixEquations_of_cylindrical_strain (n : ℕ)
    (zero : ∀ i<n+1, transverseTerm i r = 0 ∧ transverseTerm i f = 0 ∧ transverseTerm i z = 0)
    (eqs : StrainCoefficients R br bt bz r f z (n+1)) :
    SixEquations B R L b₁ (transverseTerm (n+1) r) (transverseTerm (n+1) f)
      (transverseTerm (n+1) z) (transverseTerm (n+1+1) f) := by
  let rj := transverseTerm (n+1) r
  let fj := transverseTerm (n+1) f
  let zj := transverseTerm (n+1) z
  let next := transverseTerm (n+1+1) f
  have point (φ : ℝ) (p : Plane) :
      B * dx (fj φ) p = 0 ∧ B * dy (fj φ) p = 0 ∧
      (2*B/R)*(rj φ p + dangle fj φ p) + linR L p * dx (fj φ) p + linZ L p * dy (fj φ) p = 0 ∧
      dx (rj φ) p + dy (zj φ) p = 0 ∧
      B*dx (next φ) p + (B/R)*(dangle rj φ p - fj φ p) + b₁ φ p * dx (fj φ) p
        + 2 * linR L p * dx (rj φ) p + linZ L p * (dy (rj φ) p + dx (zj φ) p) = 0 ∧
      B*dy (next φ) p + (B/R)*dangle zj φ p + b₁ φ p * dy (fj φ) p
        + linR L p * (dy (rj φ) p + dx (zj φ) p) + 2 * linZ L p * dy (zj φ) p = 0 := by
    have hm := axis φ
    have hi : ContDiffOn ℝ ∞ (inverseRadius R) U :=
      (contDiffOn_const.add (contDiff_fst.comp contDiff_snd).contDiffOn).inv hR
    have rv := layers_value (p := p) (φ := φ) hr (fun i h => (zero i h).1)
    have fv := layers_value (p := p) (φ := φ) hf (fun i h => (zero i h).2.1)
    have rx := layers_x (p := p) hu hr hm (fun i h => (zero i h).1)
    have fx := layers_x (p := p) hu hf hm (fun i h => (zero i h).2.1)
    have zx := layers_x (p := p) hu hz hm (fun i h => (zero i h).2.2)
    have ry := layers_y (p := p) (φ := φ) hu hr (fun i h => (zero i h).1)
    have fy := layers_y (p := p) (φ := φ) hu hf (fun i h => (zero i h).2.1)
    have zy := layers_y (p := p) (φ := φ) hu hz (fun i h => (zero i h).2.2)
    have rt := layers_t (p := p) hu hr hm (fun i h => (zero i h).1)
    have ft := layers_t (p := p) hu hf hm (fun i h => (zero i h).2.1)
    have zt := layers_t (p := p) hu hz hm (fun i h => (zero i h).2.2)
    -- Orthogonal-basis entries shared by the divergence and the strain.
    have rt_f := (rt.sub hu hm fv).mulLeft hu hm hi
    have ft_r := ft.add hu hm rv
    have zz := zy.add hu hm zy
    have rr := rx.add hu hm rx
    have rz := ry.add hu hm zx
    have rtEntry := fx.add hu hm rt_f
    have tz := fy.add hu hm (zt.mulLeft hu hm hi)
    have tt := (ft_r.add hu hm ft_r).mulLeft hu hm hi
    have volume := (rx.add hu hm zy).add hu hm (ft_r.mulLeft hu hm hi)
    have sx := ((rr.mulLeft hu hm hbr).add hu hm (rtEntry.mulLeft hu hm hbt)).add hu hm
      (rz.mulLeft hu hm hbz)
    have st := ((rtEntry.mulLeft hu hm hbr).add hu hm (tt.mulLeft hu hm hbt)).add hu hm
      (tz.mulLeft hu hm hbz)
    have sz := ((rz.mulLeft hu hm hbr).add hu hm (tz.mulLeft hu hm hbt)).add hu hm
      (zz.mulLeft hu hm hbz)
    have value {s : Cyl → ℝ} {k : ℕ} (h : transverseTerm k s = 0) :
        transverseTerm k s φ p = 0 := congrFun (congrFun h φ) p
    have v := volume.first.symm.trans (value eqs.volume)
    have x₀ := sx.first.symm.trans (value eqs.normalXlow)
    have y₀ := sz.first.symm.trans (value eqs.normalZlow)
    have t₁ := st.second.symm.trans (value eqs.angular)
    have x₁ := sx.second.symm.trans (value eqs.normalX)
    have y₁ := sz.second.symm.trans (value eqs.normalZ)
    rcases axisField φ with ⟨aR,aT,aZ⟩
    rcases linearField φ p with ⟨lR,lT,lZ⟩
    simp only [aR,aT,aZ,lR,lT,lZ,inverseRadius,add_zero,mul_zero,zero_mul,zero_add,sub_zero] at v x₀ y₀ t₁ x₁ y₁
    dsimp only [fj,rj,zj,next]
    exact ⟨x₀,y₀,by linear_combination t₁,v,by linear_combination x₁,by linear_combination y₁⟩
  exact ⟨fun φ p => (point φ p).1, fun φ p => (point φ p).2.1, fun φ p => (point φ p).2.2.1,
    fun φ p => (point φ p).2.2.2.1, fun φ p => (point φ p).2.2.2.2.1, fun φ p => (point φ p).2.2.2.2.2⟩

include hu axis hR hbr hbt hbz hr hf hz axisField linearField in
/-- The physical coefficient assumptions may be discharged one induction
step at a time, after the vanishing of the lower displacement layers. -/
theorem physicalEquations_of_cylindrical_strain
    (eqs : ∀ j : ℕ, 2≤j → (∀ i<j,
      transverseTerm i r = 0 ∧ transverseTerm i f = 0 ∧ transverseTerm i z = 0) →
      StrainCoefficients R br bt bz r f z j) :
    PhysicalEquations B R L b₁ r f z := by
  intro j hj lower
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact sixEquations_of_cylindrical_strain hu axis hR hbr hbt hbz hr hf hz axisField linearField
    n lower (eqs _ hj lower)

end
#print axioms physicalEquations_of_cylindrical_strain
#print axioms transverseTerm_add
#print axioms transverseTerm_sub
#print axioms sixEquations_of_cylindrical_strain
end QSR.TokamakTaylor
