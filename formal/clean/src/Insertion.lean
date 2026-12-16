import TensorBridge

/-! Compare a single quartic immersion to all three successive lower jets.
All angular coefficients outside their triangular range are zero. -/
noncomputable section
namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K] {d : ℕ}

def immersion (c : Params K ι) (p : Position K ι 2) (q : Position K ι 3)
    (r : Position K ι 4) (s : ι) : Series (Vec K) := fun n i =>
  if n = 4 then posVec r s i else pos c p q s n i

def mass (c : Params K ι) (m : Fin 5 → K) := density c + form 4 m
def fluxI (c : Params K ι) (m : Fin 5 → K) := current c + form 4 m

def totalNum (c : Params K ι) (m : Fin 5 → K) (F : ι → Series (Vec K)) (s : ι) :=
  conv scale (fluxI c m) (arc c F s) + jterm c (F s)

structure Insert (F P : ι → Series (Vec K)) (r : Position K ι d) : Prop where
  base : ∀ s, F s 0 = 0
  low : ∀ s n, n < d → ∀ j, F s n j = restrict d (P s) n j
  top : ∀ s j, F s d j = posVec r s j

theorem posVec_out (p : Position K ι d) (s : ι) (i : ℕ) (hi : d < i) : posVec p s i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    simp [posVec,vCoeff,atY,show ¬i+1 < d+1 by omega,show ¬i < d by omega]

variable {c : Params K ι} {m : Fin 5 → K} {F P : ι → Series (Vec K)}
  {r : Position K ι d}

theorem immersion_insertions (c : Params K ι) (p : Position K ι 2) (q : Position K ι 3)
    (r : Position K ι 4) :
    Insert (immersion c p q r) (pos c (emptyPos 2) (emptyPos 3)) p ∧
    Insert (immersion c p q r) (pos c p (emptyPos 3)) q ∧
    Insert (immersion c p q r) (pos c p q) r := by
  have a (n i : ℕ) (s : ι) (h : n < 4) (g : n < i) : immersion c p q r s n i = 0 := by
    interval_cases n
    · rfl
    · have e : ∃ j, i = j+2 := ⟨i-2, by omega⟩
      obtain ⟨j,rfl⟩ := e
      rfl
    · exact posVec_out p s i g
    · exact posVec_out q s i g
  refine ⟨⟨fun s => by funext i; rfl,?_, fun _ _ => rfl⟩,⟨fun s => by funext i; rfl,?_,fun _ _ => rfl⟩,⟨fun s => by funext i; rfl,?_,fun _ _ => rfl⟩⟩
  all_goals
    intro s n hn j
    by_cases hj : j ≤ n
    · rw [restrict,if_pos ⟨hn,hj⟩]
      interval_cases n <;> interval_cases j <;> rfl
    · rw [restrict,if_neg (by simp [hj])]
      exact a n j s (by omega) (by omega)

theorem mass_low (c : Params K ι) (m : Fin 5 → K) (hd : d ≤ 4) (n : ℕ) (h : n < d) (i : ℕ) :
    mass c m n i = density c n i := by
  simp [mass,form,show n ≠ 4 by omega]

theorem arc_low (h : Insert F P r) (_hd : 2 ≤ d) (dz : ∀ s, c.D 0 s = 0) (s : ι) :
    Below (arc c F s) (restrict d (arc c P s)) d := by
  constructor
  · intro n hn j
    rw [restrict]
    by_cases hj : j ≤ n
    · have eq : ∀ s, F s n j = P s n j := fun s => (h.low s n hn j).trans (if_pos ⟨hn,hj⟩)
      simp only [if_pos (And.intro hn hj),arc,eq]
    · have eq : ∀ s, F s n j = 0 := fun s => (h.low s n hn j).trans (if_neg (by simp [hj]))
      have dz' : c.D (fun _ => 0) s = 0 := dz s
      simp [arc,hj,eq,dz',show j ≠ 0 by omega]
      try rfl
  · intro i hi
    simp [arc,hi]

theorem vel_change (h : Insert F P r) (hd : 2 ≤ d) (dz : ∀ s, c.D 0 s = 0)
    (s : ι) (j : ℕ) :
    Change (arc c F s) (restrict d (arc c P s)) d j eT (deltaV (frame c) r j s) := by
  refine ⟨arc_low h hd dz s,by simp [arc,eT],?_⟩
  simp only [restrict,lt_self_iff_false,false_and,if_false,sub_zero,arc,
    show d ≠ 0 by omega, h.top, posVec]
  rfl

theorem spin_change (c : Params K ι) (h : Insert F P r) (s : ι) (j : ℕ) :
    jterm c (F s) d j - jterm c (restrict d (P s)) d j =
      (spin (frame c) d (atY r.t) j s,spin (frame c) d (atY r.u) j s,
        spin (frame c) d (vCoeff r) j s) := by
  by_cases hj : j = 0 <;> simp [jterm,restrict,spin,scale,h.top,posVec,hj,frame]

theorem current_low (c : Params K ι) (m : Fin 5 → K) (hd : d ≤ 4) :
    Below (fluxI c m) (current c) d := by
  constructor
  · intro n hn j
    simp [fluxI,form,show n ≠ 4 by omega]
  · intro j hj
    simp [fluxI,current,density,term,form,ψ,hj]

theorem num_change (h : Insert F P r) (hd : 2 ≤ d) (hu : d ≤ 4)
    (dz : ∀ s, c.D 0 s = 0) (m : Fin 5 → K) (s : ι) (j : ℕ) :
    Change (totalNum c m F s) (numerator c d P s) d j eT
     (deltaB (frame c) r j s + scale (form 4 m d j) eT) := by
  have hi := current_low c m hu
  have hv := vel_change h hd dz s j
  have a := conv_lower scale (by intros; simp [scale]) (by intros; simp [scale]) hi hv.toBelow
  have b := h.base s
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro n hn i
    simp only [totalNum,numerator,Pi.add_apply,a.same n hn,jterm,h.low s n hn]
  · intro i hi'
    simp [totalNum,a.axis i hi',jterm,b,scale]
  · simp [totalNum,conv,fluxI,current,density,term,form,ψ,arc,jterm,b,scale,eT]
  · have eq := conv_split scale (by intros; simp [scale]) (by intros; simp [scale])
      (by omega : 0 < d) hi hv.toBelow j
    have iz : fluxI c m 0 0 = 1 := by simp [fluxI,current,density,term,form,ψ]
    rw [hv.origin,iz] at eq
    simp only [totalNum,numerator,Pi.add_apply,add_sub_add_comm,eq,spin_change c h]
    rw [show fluxI c m d j = current c d j + form 4 m d j from rfl]
    have v := hv.top
    have plus (x y : Vec K) : scale (1:K) x - scale 1 y = x-y := by simp [scale]
    have minus (x y : K) : scale (x+y) (eT : Vec K) - scale x eT = scale y eT := by
      simp [scale,eT]
    rw [minus,plus,v,deltaB]
    abel

end QSR.Projection.Gauged
