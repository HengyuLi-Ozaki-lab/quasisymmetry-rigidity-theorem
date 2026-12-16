import TruncateGg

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

def Small (O : ValuationSubring K) (s x : K) := Reduces O (x/s^5) 0

theorem Small.zero (O : ValuationSubring K) (s : K) : Small O s 0 := by
  unfold Small
  rw [zero_div];exact Reduces.zero O

theorem Small.add (h : Small O s y) (k : Small O s z) : Small O s (y+z) := by
  unfold Small
  rw [add_div]
  exact saddW1f h k

theorem Small.neg (h : Small O s y) : Small O s (-y) := by
  unfold Small at *
  rw [neg_div]
  simpa only [neg_zero] using h.neg

theorem Small.times (h : Small O s y) (m : z∈O) : Small O s (y*z) := by
  unfold Small
  rw [mul_div_right_comm]
  exact smulW1f h m

structure Frame (O : ValuationSubring K) (s : K) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  nw : s≠0
  sm : Reduces O s 0
  at_one : σ 1=s
  bs : basis σ=1
  integral : ∀ i, σ i∈O

variable {b : ℕ} {P : PackT.Raw}

noncomputable def drop : PackT.Raw → PackT.Raw :=
  @PackT.Raw.rec (fun _ => PackT.Raw) .nil
    (fun i u _ r => if 5<digit i 1 then r else .node i u r)

theorem cap_drop (v : P.cap b) : (drop P).cap b := by
  induction P with
  | nil => trivial
  | node i u tail ih =>
    change PackT.Good b i ∧ tail.cap b at v
    change PackT.Raw.cap b (if 5<digit i 1 then drop tail else .node i u (drop tail))
    split
    · exact ih v.2
    · exact ⟨v.1,ih v.2⟩

theorem Frame.high (f : Frame O s σ) (i : ℕ) (hi : 5<digit i 1) :
    Small O s (PackT.value σ i) := by
  let I := Finset.range 62
  let p := fun j=>σ j ^ digit i j
  have a : ∏ j ∈ I.erase 1, p j ∈ O := by
    exact O.toSubring.prod_mem (fun j _=>O.pow_mem (f.integral j) _)
  change Small O s (∏ j ∈ I, p j)
  rw [←Finset.mul_prod_erase I p (by decide : 1∈I)]
  apply Small.times _ a
  change Reduces O (σ 1 ^ digit i 1/s^5) 0
  rw [f.at_one,div_eq_mul_inv,←pow_sub₀ _ f.nw hi.le]
  have g := f.sm.pow (digit i 1-5)
  rw [zero_pow (by omega : digit i 1-5≠0)] at g
  exact g

theorem Frame.discard (f : Frame O s σ) (v : PackT.Raw) :
    Small O s (v.meaning σ-(drop v).meaning σ) := by
  induction v with
  | nil => exact (sub_self (0:K)).symm ▸ Small.zero O s
  | node i u r ih =>
    change Small O s ((u:K)*PackT.value σ i+r.meaning σ-
       PackT.Raw.meaning σ (if 5<digit i 1 then drop r else .node i u (drop r)))
    split
    next h =>
      rw [add_sub_assoc,mul_comm]
      exact ((f.high i h).times (by simpa only [map_intCast] using f.co (u:ℂ))).add ih
    rw [PackT.Raw.mn,add_sub_add_left_eq_sub]
    exact ih

noncomputable def trim (a : PackT.Data) : PackT.Data := {a with p := drop a.p}

theorem Frame.trimmed {d : PackT.Data} (f : Frame O s σ) (a : Correct σ y d) :
    ∃ r, Correct σ r (trim d) ∧ Small O s (y-r) := by
  by_cases ok : d.ok=true
  · obtain ⟨ns,b,t⟩ := a ok
    rw [f.bs,one_pow,mul_one] at t
    have n : (d.s:K) ≠ 0 := Nat.cast_ne_zero.mpr ns
    have mv : (d.s:K)⁻¹∈O := by
      simpa only [map_inv₀,map_natCast] using f.co ((d.s:ℂ)⁻¹)
    refine ⟨(drop d.p).meaning σ/d.s,fun _=>⟨ns,cap_drop b,?_⟩,?_⟩
    · change (drop d.p).meaning σ=(drop d.p).meaning σ/d.s*(d.s:K)*basis σ^d.d
      rw [f.bs,one_pow,mul_one,div_mul_cancel₀ _ n]
    · convert (f.discard d.p).times mv using 1
      rw [t]
      field_simp
  · exact ⟨y,fun h=>(ok h).elim,by rw [sub_self];exact Small.zero _ _⟩

end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
