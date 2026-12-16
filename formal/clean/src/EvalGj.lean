import ProductGj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
open FastGg.Taylor
variable {s y z u : K} {σ : ℕ → K}

variable {n : ℕ}
variable {a b : PackT.Data} {f : Frame O s σ}

theorem Small.member (v : Small O s n y) (f : Frame O s σ) : y∈O := by
  have m := O.toSubring.mul_mem (as_member v) (O.pow_mem (as_member f.sm) n)
  rwa [div_mul_cancel₀ _ (pow_ne_zero n f.nw)] at m

def Valid (_ : Frame O s σ) (n : ℕ) (x : K) (d : PackT.Data) : Prop :=
  x∈O ∧ ∃ y, Correct σ y d ∧ Small O s n (x-y)

theorem Valid.trimmed (v : Valid f n y a) : Valid f n y (trim n a) := by
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨r,z,k⟩ := FastGj.trimmed (n:=n) f e
  refine ⟨m,r,z,?_⟩
  convert v.add k using 1
  ring

theorem Valid.start (f : Frame O s σ) (m : y∈O) (v : Correct σ y a) : Valid f n y a :=
  ⟨m,y,v,by rw [sub_self];exact Small.zero O s n⟩

theorem Valid.lit (f : Frame O s σ) (j : ℕ) : Valid f n j (PackT.Data.lit j) :=
  Valid.start f (by simpa only [map_natCast] using f.co (j:ℂ)) (Correct.lit σ j)

theorem Valid.neg (v : Valid f n y a) : Valid f n (-y) a.neg := by
  obtain ⟨m,x,e,v⟩ := v
  refine ⟨O.toSubring.neg_mem m,-x,e.neg,?_⟩
  convert v.neg using 1;ring

theorem Valid.plus (v : Valid f n y a) (w : Valid f n z b) : Valid f n (y+z) (a.plus b) := by
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨h,t,u,w⟩ := w
  exact ⟨O.toSubring.add_mem m h,x+t,e.plus u,by rw [add_sub_add_comm];exact v.add w⟩

theorem Valid.mul (v : Valid f n y a) (w : Valid f n z b) : Valid f n (y*z) (trim n (product n a b)) := by
  apply Valid.trimmed
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨h,t,u,w⟩ := w
  have mx : x∈O := by
    have r := O.toSubring.sub_mem m (v.member f)
    rwa [sub_sub_cancel] at r
  obtain ⟨a,r,s₀⟩ := product_sound (n:=n) f e u
  refine ⟨O.toSubring.mul_mem m h,a,r,?_⟩
  convert ((v.times h).add (w.times mx)).add s₀ using 1
  ring

theorem Valid.mul_s (v : Valid f n y a) (w : Valid f (n-1) z b) (hy : y=s) :
    Valid f n (y*z) (trim n (product n a b)) := by
  subst y
  apply Valid.trimmed
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨h,t,u,w⟩ := w
  have mt : t∈O := by
    have r := O.toSubring.sub_mem h (w.member f)
    rwa [sub_sub_cancel] at r
  have wz : Small O s n (s*(z-t)) := by
    cases n with
    | zero => rw [mul_comm];exact w.times m
    | succ n =>
      change Reduces O (s*(z-t)/s^(n+1)) 0
      rw [pow_succ',mul_div_mul_left _ _ f.nw]
      exact w
  obtain ⟨x₀,e₀,g⟩ := product_sound (n:=n) f e u
  refine ⟨O.toSubring.mul_mem m h,x₀,e₀,?_⟩
  convert ((v.times mt).add wz).add g using 1
  ring

noncomputable def power (n : ℕ) (a : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _=>PackT.Data) (.lit 1) (fun _ u=>trim n (product n a u))

theorem Valid.power (v : Valid f n y a) (j : ℕ) : Valid f n (y^j) (power n a j) := by
  induction j with
  | zero => rw [pow_zero];exact (show Valid f n 1 (.lit 1) by simpa only [Nat.cast_one] using Valid.lit (n:=n) f 1)
  | succ j ih => rw [pow_succ'];exact v.mul ih

noncomputable def isS : Expr68 → Bool :=
  @Expr68.rec (fun _=>Bool) (fun i=>@Nat.rec (fun _=>Bool) true (fun _ _=>false) i)
    (fun _=>false) (fun _ _=>false) (fun _ _ _ _=>false)
    (fun _ _ _ _=>false) (fun _ _ _=>false)

noncomputable def program (ρ : ℕ → PackT.Data) : Expr68 → ℕ → PackT.Data :=
  @Expr68.rec (fun _=>ℕ → PackT.Data) (fun i n=>trim n (ρ i))
    (fun i _=>.lit i) (fun _ u n=>(u n).neg)
    (fun x _ u v n=>trim n (product n (u n) (v (if isS x then n-1 else n))))
    (fun _ _ u v n=>(u n).plus (v n))
    (fun _ j u n=>power n (u n) j)

theorem eval {X : ℕ → K} {ρ : ℕ → PackT.Data}
    (j : ∀ n i, Valid f n (X i) (ρ i)) (x : X 0=s) (t : Expr68) (n : ℕ) :
    Valid f n (t.read X) (program ρ t n) := by
  induction t generalizing n with
  | atom i => exact (j n i).trimmed
  | lit j => exact Valid.lit f j
  | add _ _ a b => exact (a n).plus (b n)
  | mul u v a b =>
    change Valid _ _ _ (trim n (product n (program ρ u n) (program ρ v (if isS u then n-1 else n))))
    split
    · next h =>
      have e : u=.atom 0 := by
                                  cases u <;> try contradiction
                                  rename_i i; cases i <;> first | contradiction | rfl
      exact (a n).mul_s (b (n-1)) (by rw [e];exact x)
    exact (a n).mul (b n)
  | neg _ a => exact (a n).neg
  | pow _ j a => exact (a n).power j

theorem Valid.zero (v : Valid f n y a) (ok : zeroCheck a=true) : Small O s n y := by
  obtain ⟨_,x,e,v⟩ := v
  obtain rfl := zero_spec e (by rw [f.bs];exact one_ne_zero) ok
  rwa [sub_zero] at v

theorem curve {p : Params} (q : Curve) (n : ℕ) (f : Frame O s (point p s)) :
    Valid f n (q.atK p s) q.code := by
  have nz : basis (point p s) ≠ 0 := by rw [f.bs];exact one_ne_zero
  refine Valid.start f (q.valid f).1 ?_
  have h := FastGg.value_spec _ nz (.div (q.body.term Term55.atom) (.lit q.den))
  change Correct _ (FastGg.value _ (q.body.term Term55.atom)/(q.den:K)) _ at h
  rw [FastGg.value_term] at h
  exact h

end QSR.Integration.Ord.AxisField.Lower.FastGj
