import QSR.Release2.front_coupling.coupled_phase
import QSR.Release2.front_coupling.volume_cells

/-! Move the two actual slice residuals through a physical Jacobian, bound the
common low-weight error, and obtain a three-dimensional open zero set. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.Target QSR.LocalJet QSR.FrontVolume Smooth MeasureTheory Set Filter
open scoped Topology ContDiff

structure PhysicalBox where
  l₀ : ℝ
  l₁ : ℝ
  r₀ : ℝ
  r₁ : ℝ
  period : ℝ
  period_pos : 0<period
  X : V→V
  continuous : Continuous X
  DX : V→V→L[ℝ] V
  diff : ∀ x∈parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 period), HasFDerivAt X (DX x) x
  inj : InjOn X (parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 period))
  m : ℝ
  M : ℝ
  lower : 0<m
  upper : 0≤M
  jac : ∀ x∈parameterBox (Icc l₀ l₁) (Icc r₀ r₁) (Ioc 0 period), m≤|(DX x).det| ∧ |(DX x).det|≤M

def PhysicalBox.image (D : PhysicalBox) : Set V :=
  D.X '' parameterBox (Icc D.l₀ D.l₁) (Icc D.r₀ D.r₁) (Ioc 0 D.period)

def PhysicalBox.slice (D : PhysicalBox) (F : Smooth) (l : ℝ) :=
  ∫ r in Icc D.r₀ D.r₁, ∫ θ in (0:ℝ)..D.period,pull (F.value ∘ D.X) (l,r,θ)

theorem PhysicalBox.integrated_bound (D : PhysicalBox) {F G : Smooth} (hg : CS G)
    (pos : ∀ x,0≤F x ∧ 0≤G x) (inside : ∀ x∉D.image,F x=0) {k : ℝ} (kn : 0≤k)
    (strips : ∀ l∈Icc D.l₀ D.l₁,D.slice F l≤k*D.slice G l) :
    integral F≤(D.M*k/D.m)*integral G := by
  have h := radial_circle_to_vessel D.period_pos.le D.continuous D.diff D.inj D.lower D.upper kn D.jac
    F.regular.continuous G.regular.continuous pos strips
  change (∫ x in D.image,F x)≤_*(∫ x in D.image,G x) at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero inside] at h
  exact h.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (G.regular.continuous.integrable_of_hasCompactSupport hg) (ae_of_all _ (fun x => (pos x).2)))
    (div_nonneg (mul_nonneg D.upper kn) D.lower.le))

def density (t : ℝ) (p f : Smooth) := square (expScale t p)*f
def layerDensity (t : ℝ) (p : Smooth) (f : Fin 3→Smooth) (g : Smooth→Smooth) :=
  total fun i => density t p (g (f i))

private theorem dcs (t : ℝ) (p : Smooth) {f : Smooth} (h : CS f) : CS (density t p f) := CS_mul_left h
private theorem lcs (t : ℝ) (p : Smooth) (f : Fin 3→Smooth) {g : Smooth→Smooth}
    (h : ∀ i, CS (g (f i))) : CS (layerDensity t p f g) := CS_total fun i => dcs t p (h i)
private theorem integ_layer (t : ℝ) (p : Smooth) (f : Fin 3→Smooth) {g : Smooth→Smooth}
    (h : ∀ i,CS (g (f i))) : integral (layerDensity t p f g)=layer t p f g :=
  int_total (fun i => dcs t p (h i))
private theorem density_pos (t : ℝ) (p f : Smooth) (x : V) (h : 0≤f x) : 0≤density t p f x :=
  mul_nonneg (mul_self_nonneg _) h
private theorem layer_pos (t : ℝ) (p : Smooth) (f : Fin 3→Smooth) (g : Smooth→Smooth)
    (x : V) (h : ∀ i,0≤g (f i) x) : 0≤layerDensity t p f g x := by
  rw [layerDensity,total_val]; exact Finset.sum_nonneg fun i _ => density_pos _ _ _ _ (h i)
private theorem posg (f : Smooth) (x : V) : 0≤gradSq f x := by
  simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
private theorem posh (f : Smooth) (x : V) : 0≤hessSq f x := by
  simp only [hessSq,total_val,square,mul_val]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

def lowerDensity (t : ℝ) (p : Smooth) (f : Fin 3→Smooth) (v : Smooth) :=
  layerDensity t p f square + layerDensity t p f gradSq + density t p (square v)

private theorem support_lap {f : Smooth} {x : V} (outside : x∉tsupport f.value) : lap f x=0 := by
  have near := not_mem_tsupport_iff_eventuallyEq.mp outside
  have first (i : Fin 3) : (D i f).value =ᶠ[𝓝 x] 0 := by
    filter_upwards [near.eventuallyEq_nhds] with y hy
    change fderiv ℝ f.value y _=0
    rw [hy.fderiv_eq]; simp
  simp only [lap,total_val]
  apply Finset.sum_eq_zero
  intro i _
  change fderiv ℝ (D i f).value x _=0
  rw [(first i).fderiv_eq]; simp

private theorem scaled_error {k μ X W Y E : ℝ} (kn : 0≤k) (xp : 0≤X) (yn : 0≤Y)
    (low : W≤μ*Y) (bound : E≤k*(X+W)) :
    E≤k*max 1 μ*(X+Y) := by
  have a := le_max_left 1 μ
  have b := le_max_right 1 μ
  have mid : X+W≤max 1 μ*(X+Y) := by
    nlinarith only [low,mul_le_mul_of_nonneg_right a xp,mul_le_mul_of_nonneg_right b yn]
  simpa only [mul_assoc] using bound.trans (mul_le_mul_of_nonneg_left mid kn)

theorem slice_tag_crossing (s : Smooth) {K₀ : Set V} (ne : K₀.Nonempty)
    (comp : IsCompact K₀) (level : ∀ x∈K₀,s x=0) (reg : ∀ x∈K₀,0<gradSq s x) :
    ∃ (lam : ℝ) (O : Set V) (T : ℝ), 0<lam ∧ IsOpen O ∧ K₀⊆O ∧ 1≤T ∧
    ∀ (D : PhysicalBox) (f : Fin 3→Smooth) (v e : Smooth) (b k : ℝ), 0≤k →
      (∀ i, CS (f i) ∧ tsupport (f i).value⊆O ∩ D.image) → CS v → tsupport v.value⊆D.image → CS e →
      let p := expScale (-lam) s
      (∀ x,e x≠0 → p x≤b) →
      (∀ t≥T,∀ l∈Icc D.l₀ D.l₁,
        D.slice (layerDensity t p f lapSq) l≤k*D.slice (lowerDensity t p f v+density t p (square e)) l ∧
        D.slice (cn (t^2)*density t p (square v)) l≤
          k*D.slice (lowerDensity t p f v+layerDensity t p f hessSq+density t p (square e)) l) →
      ∀ x,b<p x → v x=0 ∧ ∀ i,f i x=0 := by
  obtain ⟨lam,O,C,T,lp,op,inside,cp,tp,mark⟩ := compact_tag_crossing s ne comp level reg
  refine ⟨lam,O,T,lp,op,inside,tp,?_⟩
  intro D f v e b k kn hf hv vbox he p low strips
  let m := ∫ x,(e x)^2
  let H := D.M*k/D.m
  let A := max C (H*max 1 m)
  have hn : 0≤H := div_nonneg (mul_nonneg D.upper kn) D.lower.le
  have a1 : 1≤A := cp.trans (le_max_left ..)
  have asq : A≤A^2 := by nlinarith [sq_nonneg (A-1)]
  have both (t : ℝ) (ht : T≤t) :
      layer t p f lapSq≤A*(layer t p f square+layer t p f gradSq+weighted t p (square v)+Real.exp (2*t*b)) ∧
      t^2*weighted t p (square v)≤A^2*(layer t p f square+layer t p f gradSq+
        layer t p f hessSq+weighted t p (square v)+Real.exp (2*t*b)) := by
    have sqc (i) : CS (square (f i)) := CS_mul_right (hf i).1
    have gc (i) := grad_cs (hf i).1
    have hc (i) := hessian_cs (hf i).1
    have lc (i) : CS (lapSq (f i)) :=
      CS_mul_right (CS_total (fun j => CS_D (CS_D (hf i).1 j) j))
    have lv : CS (density t p (square v)) := dcs t p (CS_mul_right (b:=v) hv)
    have le' : CS (density t p (square e)) := dcs t p (CS_mul_right (b:=e) he)
    have c0 := lcs t p f sqc
    have c1 := lcs t p f gc
    have c2 := lcs t p f hc
    have cl : CS (lowerDensity t p f v) := CS_add (CS_add c0 c1) lv
    have il : integral (lowerDensity t p f v)=layer t p f square+layer t p f gradSq+weighted t p (square v) := by
      rw [lowerDensity,int_add (CS_add c0 c1) lv,int_add c0 c1,integ_layer t p f sqc,integ_layer t p f gc]; rfl
    have vl (x) : 0≤lowerDensity t p f v x :=
      add_nonneg (add_nonneg (layer_pos _ _ _ _ _ (fun i => mul_self_nonneg (f i x))) (layer_pos _ _ _ _ _ (fun i => posg (f i) x)))
        (density_pos _ _ _ _ (mul_self_nonneg (v x)))
    have h2 (x) : 0≤layerDensity t p f hessSq x := layer_pos _ _ _ _ _ (fun i => posh (f i) x)
    have er (x) : 0≤density t p (square e) x := density_pos _ _ _ _ (mul_self_nonneg (e x))
    have l0 : 0 ≤ integral (lowerDensity t p f v) := integral_nonneg vl
    have l2 : 0 ≤ integral (layerDensity t p f hessSq) := integral_nonneg h2
    have loss : integral (density t p (square e))≤m*Real.exp (2*t*b) := by
      change weighted t p (square e)≤_
      rw [weighted_square]
      exact QSR.TokamakInterfaceGap.compact_error_below_cutoff e.regular.continuous he
        (fun _ _ => p.regular.continuous.continuousAt) low (by linarith)
    have sl := D.integrated_bound (CS_add cl le') (fun x => ⟨layer_pos _ _ _ lapSq x (fun i => mul_self_nonneg _),
        add_nonneg (vl x) (er x)⟩) (fun x hx => by
          rw [layerDensity,total_val]
          apply Finset.sum_eq_zero; intro i _
          have z := support_lap (f:=f i) (fun h => hx ((hf i).2 h).2)
          simp [density,lapSq,square,mul_val,z]) kn (fun l hl => (strips t ht l hl).1)
    rw [int_add cl le'] at sl
    have sr := D.integrated_bound (CS_add (CS_add cl c2) le') (fun x => ⟨mul_nonneg (sq_nonneg t)
        (density_pos _ _ _ _ (mul_self_nonneg (v x))),add_nonneg (add_nonneg (vl x) (h2 x)) (er x)⟩)
        (fun x hx => by
          have z : v.value x=0 := (not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (vbox h))).self_of_nhds
          simp [density,square,cn_val,mul_val,z]) kn (fun l hl => (strips t ht l hl).2)
    rw [int_scale,int_add (CS_add cl c2) le',int_add cl c2] at sr
    have yen := (Real.exp_pos (2*t*b)).le
    have b1 := (scaled_error hn l0 yen loss sl).trans (mul_le_mul_of_nonneg_right
      (le_max_right C (H*max 1 m)) (add_nonneg l0 yen))
    have b2 := (scaled_error hn (add_nonneg l0 l2) yen loss sr).trans (mul_le_mul_of_nonneg_right
      ((le_max_right C (H*max 1 m)).trans asq) (add_nonneg (add_nonneg l0 l2) yen))
    rw [integ_layer t p f lc,il] at b1
    rw [il,integ_layer t p f hc] at b2
    exact ⟨b1,by simpa only [weighted,density,add_assoc,add_left_comm,add_comm] using b2⟩
  exact mark f v (fun i => (hf i).1) hv (fun i => (hf i).2.trans inter_subset_left) A (le_max_left ..) b
    (fun t ht => (both t ht).1) (fun t ht => (both t ht).2)

#print axioms slice_tag_crossing
end QSR.FrontCarleman
