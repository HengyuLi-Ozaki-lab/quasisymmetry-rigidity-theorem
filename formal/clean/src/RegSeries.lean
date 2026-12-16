import Symbol

/-! Smoothness on jet space, including each coefficient of the formal
magnetic series. The fourth derivative is held fixed throughout. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {c : Coeff} {r : Remaining} {z : Pair} {x : Jet}

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def RegSeries (x : Jet) (q : Jet → Series E) :=
  ∀ n j, ContDiffAt ℝ ∞ (fun y => q y n j) x

theorem sm_formalD {f : Jet → ℝ} (g : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (formalD z f) x := by
  have t : ContDiffAt ℝ ∞ (fun v : Jet => (lowRate v,z)) x := by
    unfold lowRate
    fun_prop
  exact (g.fderiv_right (m:=∞) (by simp)).clm_apply t

theorem reg_conv {v : Jet → Series E} {w : Jet → Series F}
    (p : E → F → G) (sm : ContDiff ℝ ∞ (fun t : E × F => p t.1 t.2))
    (a : RegSeries x v) (b : RegSeries x w) :
    RegSeries x (fun i => conv p (v i) (w i)) := by
  intro n j
  unfold conv
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro l _
  exact sm.contDiffAt.comp x ((a i l).prodMk (b (n-i) (j-l)))

theorem reg_rest {q : Jet → Series E} (l : ℕ) (a : RegSeries x q) :
    RegSeries x (fun i => restrict l (q i)) := by
  intro n j
  simp only [restrict]
  split_ifs
  · exact a n j
  · exact contDiffAt_const

theorem reg_scale {q : Jet → Vec ℝ} (d : ℝ) (a : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun t => scale d (q t)) x :=
  sscale.contDiffAt.comp x ((contDiffAt_const (c:=d)).prodMk a)

theorem reg_shift {q : Jet → Series (Vec ℝ)} (a : RegSeries x q) :
    RegSeries x (fun s => dX (q s)) ∧ RegSeries x (fun s => dY (q s)) ∧
      RegSeries x (fun s => radial (q s)) :=
  ⟨fun n j => reg_scale _ (a (n+1) j),fun n j => reg_scale _ (a (n+1) (j+1)),
    fun n j => reg_scale _ (a n j)⟩

theorem reg_arc {q : Jet → Series (Vec ℝ)} (hk : k x.1 ≠ 0) (a : RegSeries x q) :
    RegSeries x (arc (config c r z) q) := by
  intro n j
  by_cases hn : n = 0
  · simp only [arc,hn,if_true]
    exact contDiffAt_const
  have g := a n j
  have dx := sm_formalD (z:=z) g.fst
  have dy := sm_formalD (z:=z) g.snd.fst
  have dz := sm_formalD (z:=z) g.snd.snd
  have kv : ContDiffAt ℝ ∞ (config c r z).k x := sm_k.comp x contDiffAt_fst
  have tv : ContDiffAt ℝ ∞ (config c r z).τ x := (sm_tau hk).comp x contDiffAt_fst
  simp only [arc,hn,if_false]
  exact (dx.sub (kv.mul g.snd.fst)).prodMk
    (((dy.add (kv.mul g.fst)).sub (tv.mul g.snd.snd)).prodMk (dz.add (tv.mul g.snd.fst)))

theorem reg_num {q : Jet → Series (Vec ℝ)} (hk : k x.1 ≠ 0) (l : ℕ) (a : RegSeries x q) :
    RegSeries x (numerator (config c r z) l q) := by
  have g := reg_rest l a
  let p := config c r z
  have cn : RegSeries x (fun _ => current p) := fun _ _ => contDiffAt_const
  have b := reg_conv scale sscale cn (reg_rest l (reg_arc (c:=c) (r:=r) (z:=z) hk a))
  have u : RegSeries x (fun s => jterm p (restrict l (q s))) := by
    intro n i
    simp only [jterm]
    split_ifs
    · exact (reg_scale (p.b * (i+1)) (g n (i+1))).sub contDiffAt_const
    · exact (reg_scale (p.b * (i+1)) (g n (i+1))).sub (reg_scale (p.a * (↑n+1-i)) (g n (i-1)))
  intro n i
  exact (b n i).add (u n i)

theorem reg_atY {n : ℕ} {p : Fin n → Jet → ℝ}
    (g : ∀ i, ContDiffAt ℝ ∞ (p i) x) (i : ℕ) : ContDiffAt ℝ ∞ (atY p i) x := by
  unfold atY
  split
  · exact g _
  · exact contDiffAt_const

theorem reg_empty (n i : ℕ) :
    ContDiffAt ℝ ∞ (fun t => posVec (emptyPos n : Position ℝ Jet n) t i) x := by
  cases i <;> simp only [posVec,emptyPos,vCoeff,atY] <;> split_ifs <;>
    change ContDiffAt ℝ ∞ (fun _ => (0:Vec ℝ)) x <;> exact contDiffAt_const

theorem reg_pos {p : Position ℝ Jet 2} (hk : k x.1 ≠ 0)
    (s : ∀ i, ContDiffAt ℝ ∞ (fun t => posVec p t i) x) :
    RegSeries x (pos (config c r z) p (emptyPos 3)) := by
  have kv : ContDiffAt ℝ ∞ (config c r z).k x := sm_k.comp x contDiffAt_fst
  have jv : ContDiffAt ℝ ∞ (config c r z).S x := sm_j.comp x contDiffAt_fst
  intro n i
  cases n with
  | zero => exact contDiffAt_const
  | succ n =>
    cases n with
    | zero =>
      match i with
      | 0 => exact contDiffAt_const.prodMk ((contDiffAt_const.div kv hk).prodMk (kv.mul jv))
      | 1 => exact contDiffAt_const.prodMk (contDiffAt_const.prodMk kv)
      | _+2 => exact contDiffAt_const
    | succ n =>
      match n with
      | 0 => exact s i
      | 1 => exact reg_empty 3 i
      | _+2 => exact contDiffAt_const

theorem sm_pos (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) (n i : ℕ) :
    ContDiffAt ℝ ∞ (fun x => pos (config c r z) (quadratic c) (emptyPos 3) x n i) x := by
  have t (j : Fin 3) : ContDiffAt ℝ ∞ ((quadratic c).t j) x := by
    simp only [quadratic,pos_t]
    split_ifs
    · exact (sm_t₀ (c:=c) hk).comp x contDiffAt_fst
    · exact (sm_t₁ (c:=c) hk).comp x contDiffAt_fst
    · exact (sm_t₂ (c:=c)).comp x contDiffAt_fst
  have u (j : Fin 3) : ContDiffAt ℝ ∞ ((quadratic c).u j) x := by
    simp only [quadratic,pos_u]
    split_ifs
    · exact (sm_u₀ (c:=c) hk).comp x contDiffAt_fst
    · exact (sm_u₁ (c:=c) hk).comp x contDiffAt_fst
    · exact (sm_u₂ (c:=c) hk).comp x contDiffAt_fst
  have v (j : Fin 2) : ContDiffAt ℝ ∞ ((quadratic c).v j) x := by
    simp only [quadratic,pos_v]
    split_ifs
    · exact (sm_v₀ (c:=c) hk).comp x contDiffAt_fst
    · exact (sm_v₁ (c:=c) hk).comp x contDiffAt_fst
  have bin (j : ℕ) : ContDiffAt ℝ ∞ (vCoeff (quadratic c) j) x := by
    cases j with
    | zero => exact (sm_middle ha hk).comp x contDiffAt_fst
    | succ j => exact reg_atY v j
  exact reg_pos (c:=c) (r:=r) (z:=z) (p:=quadratic c) hk
    (fun j => (reg_atY t j).prodMk ((reg_atY u j).prodMk (bin j))) n i

end QSR.Integration.Ord.Lead
