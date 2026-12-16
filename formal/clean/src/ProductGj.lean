import ClipGj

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
variable {P Q : PackT.Raw} {b d : ℕ}

noncomputable def crop (n : ℕ) (P Q : PackT.Raw) : PackT.Raw :=
  @PackT.Raw.rec (fun _=>PackT.Raw) .nil
    (fun i u _ r => (PackT.Raw.times i u (drop (n-digit i 1) Q)).plus r) P

theorem Small.shift (f : Frame O s σ) (i : ℕ) (hy : Small O s (n-digit i 1) y) :
    Small O s n (PackT.value σ i*y) := by
  let I := Finset.range 62
  let p := fun j=>σ j ^ digit i j
  have a : ∏ j ∈ I.erase 1, p j ∈ O := by
    exact O.toSubring.prod_mem (fun j _=>O.pow_mem (f.integral j) _)
  change Small O s n ((∏ j ∈ I, p j)*y)
  rw [←Finset.mul_prod_erase I p (by decide : 1∈I),mul_right_comm]
  apply Small.times _ a
  change Reduces O (σ 1 ^ digit i 1*y/s^n) 0
  rw [f.at_one]
  convert smulW1f hy (O.pow_mem (as_member f.sm) (digit i 1-n)) using 1
  have eq := congrArg (fun j=>s^j)
    (show digit i 1+(n-digit i 1)=digit i 1-n+n by omega)
  dsimp only at eq
  rw [pow_add,pow_add] at eq
  field_simp [f.nw]
  linear_combination y*eq

theorem cropped (n : ℕ) (f : Frame O s σ) (hp : P.cap d) (hq : Q.cap b) (le : d+b<65536) :
    Small O s n (P.meaning σ*Q.meaning σ-(crop n P Q).meaning σ) ∧ (crop n P Q).cap (d+b) := by
  induction P with
  | nil =>
    refine ⟨?_,trivial⟩
    change Small _ _ _ (0*_-0)
    rw [zero_mul,sub_self]; exact Small.zero _ _ _
  | node i u p ih =>
    obtain ⟨e,c⟩ := ih hp.2
    obtain ⟨z,r⟩ := PackT.Raw.times_spec σ hp.1 u (cap_drop (n-digit i 1) hq) le
    change Small _ _ _ (_-PackT.Raw.meaning σ
      ((PackT.Raw.times i u (drop (n-digit i 1) Q)).plus (crop n p Q))) ∧ _
    refine ⟨?_,PackT.Raw.plus_cap r c⟩
    rw [PackT.Raw.plus_spec,z,PackT.Raw.mn]
    convert ((Small.shift (n:=n) f i (discard _ f Q)).times
      (show (u:K)∈O by simpa only [map_intCast] using f.co (u:ℂ))).add e using 1
    ring

noncomputable def product (n : ℕ) (a b : PackT.Data) : PackT.Data :=
  {a.mul b with p := crop n a.p b.p}

theorem product_sound {a b : PackT.Data} (f : Frame O s σ) (x : Correct σ y a)
    (w : Correct σ z b) : ∃ r, Correct σ r (product n a b) ∧ Small O s n (y*z-r) := by
  let d := a.mul b
  let p := crop n a.p b.p
  by_cases ok : d.ok=true
  · have v := x.mul w ok
    simp only [d,PackT.Data.mul,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := v.2.2
    rw [f.bs,one_pow,mul_one] at h
    have nz : (d.s:K)≠0 := Nat.cast_ne_zero.mpr v.1
    have mv : (d.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using f.co ((d.s:ℂ)⁻¹)
    obtain ⟨e,r⟩ := cropped n f (x ok.1.1).2.1 (w ok.1.2).2.1 ok.2
    refine ⟨p.meaning σ/d.s,fun _=>⟨v.1,r,?_⟩,?_⟩
    · change p.meaning σ=p.meaning σ/d.s*(d.s:K)*basis σ^d.d
      rw [f.bs,one_pow,mul_one,div_mul_cancel₀ _ nz]
    · change (a.p.fast b.p).meaning σ=y*z*d.s at h
      rw [← (PackT.Raw.fast_spec σ (x ok.1.1).2.1 (w ok.1.2).2.1 ok.2).1,h] at e
      convert e.times mv using 1
      change y*z-p.meaning σ/d.s=(y*z*d.s-p.meaning σ)*(d.s:K)⁻¹
      field_simp
  · exact ⟨y*z,fun h=>(ok h).elim,by rw [sub_self];exact Small.zero _ _ _⟩

end QSR.Integration.Ord.AxisField.Lower.FastGj
