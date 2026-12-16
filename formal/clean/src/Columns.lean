import Insertion
noncomputable section
namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K] {d : ℕ}

theorem columns {X L : Series (Vec K)} {v : ℕ → Vec K} {a : Vec K}
    (hd : 2 ≤ d) (z : ∀ i, 1 < i → X 1 i = 0)
    (h : ∀ j : Fin (d+1), Change X L d j.val a (v j.val)) (i : Fin d) :
    Change (dX X) (dX L) (d-1) i.val (X 1 0) (scale ((d:K)-i.val) (v i.val)) ∧
    Change (dY X) (dY L) (d-1) i.val (X 1 1) (scale ((i.val:K)+1) (v (i.val+1))) := by
  have eq := h i.castSucc
  have change (t : K) (x y : Vec K) : scale t x - scale t y = scale t (x-y) := by
    simp [scale,mul_sub]
  have a1 : d-1+1=d := by omega
  have a2 : ((d-1:ℕ):K)+1=d := by rw [← Nat.cast_succ,Nat.succ_eq_add_one,a1]
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro n hn j
      rw [dX,dX,eq.same (n+1) (by omega)]
    · intro j hj
      by_cases j1 : j = 1
      · simp [dX,j1,scale]
      · simp [dX,z j (by omega),scale]
    · simp [dX,scale]
    · simp only [dX,a1,a2,change]
      exact congrArg (scale ((d:K)-i.val)) eq.top
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro n hn j
      rw [dY,dY,eq.same (n+1) (by omega)]
    · intro j hj
      simp [dY,z (j+1) (by omega),scale]
    · simp [dY,scale]
    · simp only [dY,a1,change]
      exact congrArg (scale ((i.val:K)+1)) (h i.succ).top

variable {c : Params K ι} {F P : ι → Series (Vec K)}
  {r : Position K ι d}

theorem pos_change (h : Insert F P r) (_hd : 2 ≤ d) (s : ι) (i : ℕ) :
    Change (F s) (restrict d (P s)) d i 0 (posVec r s i) := by
  refine ⟨⟨h.low s,fun j _ => by simp [h.base]⟩,by simp [h.base],?_⟩
  simp [h.top,restrict]

theorem rad_change (h : Insert F P r) (_hd : 2 ≤ d) (s : ι) (i : ℕ) :
    Change (radial (F s)) (radial (restrict d (P s))) d i 0 (scale d (posVec r s i)) := by
  refine ⟨⟨?_,fun _ _ => by simp [radial,scale]⟩,by simp [radial,scale],?_⟩
  · intro n hn j
    rw [radial,radial,h.low s n hn]
  · simp [radial,h.top,restrict,scale]

structure First (c : Params K ι) (F : ι → Series (Vec K)) : Prop where
  x : ∀ s, F s 1 0 = eX (frame c) s
  y : ∀ s, F s 1 1 = eY (frame c) s
  z : ∀ s j, 1 < j → F s 1 j = 0

theorem first_pos (c : Params K ι) (p : Position K ι 2) (q : Position K ι 3)
    (r : Position K ι 4) : First c (immersion c p q r) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro s j hj
  obtain ⟨i,rfl⟩ : ∃ i, j = i + 2 := ⟨j-2,by omega⟩
  rfl

theorem pos_columns (h : Insert F P r) (hd : 2 ≤ d) (f : First c F) (s : ι) (i : Fin d) :
    Change (dX (F s)) (dX (restrict d (P s))) (d-1) i.val (eX (frame c) s)
      (scale ((d:K)-i.val) (posVec r s i.val)) ∧
    Change (dY (F s)) (dY (restrict d (P s))) (d-1) i.val (eY (frame c) s)
      (scale ((i.val:K)+1) (posVec r s (i.val+1))) := by
  rw [← f.x,← f.y]
  exact columns hd (f.z s) (fun j => pos_change h hd s j.val) i

end QSR.Projection.Gauged
