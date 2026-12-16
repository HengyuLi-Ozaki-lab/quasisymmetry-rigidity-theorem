import DropGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
namespace Taylor
variable {s y z u : K} {σ : ℕ → K}

variable {a b : PackT.Data} {f : Frame O s σ}

theorem Small.member (v : Small O s y) (f : Frame O s σ) : y∈O := by
  have m := O.toSubring.mul_mem (as_member v) (O.pow_mem (as_member f.sm) 5)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 5 f.nw)] at m

def Valid (_ : Frame O s σ) (x : K) (d : PackT.Data) : Prop :=
  x∈O ∧ ∃ y, Correct σ y d ∧ Small O s (x-y)

theorem Valid.trimmed (v : Valid f y a) : Valid f y (trim a) := by
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨r,z,k⟩ := f.trimmed e
  refine ⟨m,r,z,?_⟩
  convert v.add k using 1
  ring

theorem Valid.start (f : Frame O s σ) (m : y∈O) (v : Correct σ y a) : Valid f y a :=
  ⟨m,y,v,by rw [sub_self];exact Small.zero O s⟩

theorem Valid.lit (f : Frame O s σ) (n : ℕ) : Valid f n (PackT.Data.lit n) :=
  Valid.start f (by simpa only [map_natCast] using f.co (n:ℂ)) (Correct.lit σ n)

theorem Valid.neg (v : Valid f y a) : Valid f (-y) a.neg := by
  obtain ⟨m,x,e,v⟩ := v
  refine ⟨O.toSubring.neg_mem m,-x,e.neg,?_⟩
  convert v.neg using 1;ring

theorem Valid.plus (v : Valid f y a) (w : Valid f z b) : Valid f (y+z) (a.plus b) := by
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨n,t,u,w⟩ := w
  exact ⟨O.toSubring.add_mem m n,x+t,e.plus u,by rw [add_sub_add_comm];exact v.add w⟩

theorem Valid.mul (v : Valid f y a) (w : Valid f z b) : Valid f (y*z) (trim (a.mul b)) := by
  apply Valid.trimmed
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨n,t,u,w⟩ := w
  have mx : x∈O := by
    have r := O.toSubring.sub_mem m (v.member f)
    rwa [sub_sub_cancel] at r
  refine ⟨O.toSubring.mul_mem m n,x*t,e.mul u,?_⟩
  convert (v.times n).add (w.times mx) using 1
  ring

noncomputable def power (a : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _=>PackT.Data) (.lit 1) (fun _ u=>trim (a.mul u))

theorem Valid.power (v : Valid f y a) (n : ℕ) : Valid f (y^n) (power a n) := by
  induction n with
  | zero => rw [pow_zero];exact (show Valid f 1 (.lit 1) by simpa only [Nat.cast_one] using Valid.lit f 1)
  | succ n ih => rw [pow_succ'];exact v.mul ih

noncomputable def program (ρ : ℕ → PackT.Data) : Expr68 → PackT.Data :=
  @Expr68.rec (fun _=>PackT.Data) ρ .lit (fun _ u=>u.neg)
    (fun _ _ u v=>trim (u.mul v)) (fun _ _ u v=>u.plus v)
    (fun _ n u=>power u n)

theorem eval {X : ℕ → K} {ρ : ℕ → PackT.Data}
    (j : ∀ i, Valid f (X i) (ρ i)) (t : Expr68) :
    Valid f (t.read X) (program ρ t) := by
  induction t with
  | atom i => exact j i
  | lit n => exact Valid.lit f n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | pow _ n a => exact a.power n

theorem Valid.zero (v : Valid f y a) (ok : zeroCheck a=true) : Small O s y := by
  obtain ⟨_,x,e,v⟩ := v
  obtain rfl := zero_spec e (by rw [f.bs];exact one_ne_zero) ok
  rwa [sub_zero] at v

end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
