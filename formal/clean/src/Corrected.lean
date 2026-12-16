import Balance
import Division

/-! Restore the magnetic degree d *before* taking the column derivatives.
The old solver for an arbitrary Lower is used without modifying it. -/
noncomputable section
namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K] {d : ℕ}
  {c : Params K ι} {m : Fin 5 → K} {F B P : ι → Series (Vec K)} {r : Position K ι d}

def completeLower (c : Params K ι) (d : ℕ) (P : ι → Series (Vec K)) : Lower K ι d :=
  let F := fun s => restrict d (P s)
  let L := divided c d P
  { lower c d P with
    rot := fun i s => conv dot (dX (L s)) (dY (F s)) (d-1) i.val -
      conv dot (dY (L s)) (dX (F s)) (d-1) i.val - curlTarget c (d-1) i.val }

def completeLayers (c : Params K ι) : Layers K ι :=
  ⟨completeLower c 2 (pos c (emptyPos 2) (emptyPos 3)),
    fun p => completeLower c 3 (pos c p (emptyPos 3)),
    fun p q => completeLower c 4 (pos c p q)⟩

theorem field_delta (h : Balance c m F B) (dz : ∀ s, c.D 0 s = 0)
    (a : Insert F P r) (hd : 2 ≤ d) (hu : d ≤ 4) (s : ι) (j : Fin (d+1)) :
    Change (B s) (divided c d P s) d j.val eT (deltaB (frame c) r j.val s) := by
  exact divided_change (M:=mass c m) (common:=form 4 m d) (N:=totalNum c m F s) hd hu
    (mass_low c m hu) (fun _ _ => rfl) (fun n hn => h.support s n (hn.trans hu))
    (fun n hn => h.field s n (hn.trans hu)) (fun i => num_change a hd hu dz m s i.val) j

theorem first_field (h : Balance c m F B) (dz : ∀ s, c.D 0 s = 0)
    {p : Position K ι 2} (a : Insert F (pos c (emptyPos 2) (emptyPos 3)) p)
    (s : ι) : B s 1 0 = (frame c).BX s ∧ B s 1 1 = (frame c).BY s := by
  have eq (i : ℕ) := (field_delta h dz a le_rfl (by decide) s 0).same 1 (by decide) i
  exact ⟨(eq 0).trans (divided_below (by decide) (by decide) _),
         (eq 1).trans (divided_below (by decide) (by decide) _)⟩

theorem field_columns (h : Balance c m F B) (dz : ∀ s, c.D 0 s = 0)
    (a : Insert F P r) (hd : 2 ≤ d) (hu : d ≤ 4) (s : ι)
    (b1 : B s 1 0 = (frame c).BX s ∧ B s 1 1 = (frame c).BY s) (i : Fin d) :
    Change (dX (B s)) (dX (divided c d P s)) (d-1) i.val ((frame c).BX s)
      (scale ((d:K)-i.val) (deltaB (frame c) r i.val s)) ∧
    Change (dY (B s)) (dY (divided c d P s)) (d-1) i.val ((frame c).BY s)
      (scale ((i.val:K)+1) (deltaB (frame c) r (i.val+1) s)) := by
  rw [← b1.1,← b1.2]
  exact columns (v:=fun j => deltaB (frame c) r j s) hd (h.support s 1 (by decide))
    (field_delta h dz a hd hu s) i

private theorem vel_lower {p q : Series (Vec K)} {i : ℕ} {v : Vec K}
    (h : Change p q d i eT v) (hd : 2 ≤ d) :
    Change p q (d-1) i eT 0 :=
  ⟨⟨fun n hn => h.same n (by omega),h.axis⟩,h.origin,sub_eq_zero.mpr (h.same _ (by omega) _)⟩

theorem endpoint_balance (h : Balance c m F B) (dz : ∀ s, c.D 0 s = 0)
    (fp : First c F) (fb : ∀ s, B s 1 0 = (frame c).BX s ∧ B s 1 1 = (frame c).BY s)
    (a : Insert F P r) (hd : 2 ≤ d) (hu : d ≤ 4) :
    Endpoint (frame c) (completeLower c d P) r := by
  have prod := products_of_balance h hd hu
  have num := num_change a hd hu dz m
  have vel := vel_change a hd dz
  have x := pos_columns a hd fp
  refine ⟨?_,?_,?_,?_⟩
  · intro j s
    have diff := radial_split (r:=r) (j:=j) (s:=s) (by omega : 0 < d) (num s j.val) (rad_change a hd s j.val)
    have b := prod.rad j s
    simp only [factorsAt] at b
    simp only [completeLower,lower,← diff,b]
    ring
  · intro j s
    have diff := dot_split (by omega : 0 < d) (num s j.val) (vel s j.val)
    have b := prod.lng j s
    simp only [factorsAt] at b
    rw [b,common_cancel] at diff
    simp only [completeLower,lower,lngEnd]
    linear_combination -diff
  · intro j s
    have hv := vel_lower (vel s j.val) hd
    have diff := determinant_split (r:=r) (f:=frame c) (j:=j) (s:=s) hd hv (x s j).1 (x s j).2
    have b := prod.vol j s
    simp only [factorsAt] at b
    simp only [completeLower,lower,← diff,b]
    ring
  · intro i hi s
    let j : Fin d := ⟨i,hi⟩
    have y := field_columns h dz a hd hu s (fb s) j
    have diff := exterior_split (r:=r) (f:=frame c) (j:=j.val) (s:=s) hd
      (x s j).1 (x s j).2 y.1 y.2
    have b := prod.rot j s
    simp only [factorsAt] at b
    rw [b] at diff
    simp only [atY,dif_pos hi,completeLower]
    change _ + rotEnd (frame c) r j.val s = 0
    rw [← diff]
    dsimp [j]
    ring

theorem full_of_balance {p : Position K ι 2} {q : Position K ι 3} {r : Position K ι 4}
    (h : Balance c m (immersion c p q r) B) (dz : ∀ s, c.D 0 s = 0) :
    full (frame c) (completeLayers c) p q r := by
  obtain ⟨u,v,w⟩ := immersion_insertions c p q r
  have b1 := first_field h dz u
  have p1 := first_pos c p q r
  exact ⟨(endpoint_iff _ _ _).mp (endpoint_balance h dz p1 b1 u le_rfl (by decide)),
    (endpoint_iff _ _ _).mp (endpoint_balance h dz p1 b1 v (by decide) (by decide)),
    (endpoint_iff _ _ _).mp (endpoint_balance h dz p1 b1 w (by decide) le_rfl)⟩

theorem force_six [CharZero K] {p : Position K ι 2} {q : Position K ι 3} {r : Position K ι 4}
    (h : Balance c m (immersion c p q r) B) (dz : ∀ s, c.D 0 s = 0)
    (ha : c.a ≠ 0) (hk : ∀ s, c.k s ≠ 0) :
    let f := frame c
    let L := completeLayers c
    p = jet2 f L ∧ q = jet3 f L ∧ r = jet4 f L ∧ six f L :=
  (jet_recovery (frame c) (completeLayers c) ha hk p q r).mp (full_of_balance h dz)

end QSR.Projection.Gauged
