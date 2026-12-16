import Final2t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

structure Env (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  integral : ∀ i, σ i ∈ O
  nz : basis σ ≠ 0
  unit : (basis σ)⁻¹ ∈ O
  sq : σ 1 ^ 2 = -1

def Mod (O : ValuationSubring K) (σ : ℕ → K) (x : K) (p : Data) : Prop :=
  p.ok = true → x ∈ O ∧ ∃ a ∈ O, Correct σ (x + σ 3 ^ 6 * a) p

theorem strict (c : Correct σ x p) (mx : x ∈ O) : Mod O σ x p := by
  intro _
  exact ⟨mx,0,O.zero_mem,by simpa only [mul_zero, add_zero]⟩

theorem Mod.plus (a : Mod O σ x p) (b : Mod O σ y q) : Mod O σ (x+y) (p.plus q) := by
  intro h
  simp only [Data.plus,Bool.and_eq_true] at h
  obtain ⟨mx,u,mu,cu⟩ := a h.1.1
  obtain ⟨my,v,mv,cv⟩ := b h.1.2
  exact ⟨O.toSubring.add_mem mx my,u+v,O.toSubring.add_mem mu mv,by
    rw [mul_add,add_add_add_comm];exact cu.plus cv⟩

theorem Mod.neg (a : Mod O σ x p) : Mod O σ (-x) p.neg := by
  intro h
  simp only [Data.neg,Bool.and_eq_true] at h
  obtain ⟨mx,u,mu,cu⟩ := a h.1
  exact ⟨O.toSubring.neg_mem mx,-u,O.toSubring.neg_mem mu,by
    rw [mul_neg,←neg_add];exact cu.neg⟩

theorem Mod.mul (a : Mod O σ x p) (b : Mod O σ y q) (e : Env O σ) :
    Mod O σ (x*y) (p.mul q) := by
  intro h
  simp only [Data.mul,Bool.and_eq_true] at h
  obtain ⟨mx,u,mu,cu⟩ := a h.1.1
  obtain ⟨my,v,mv,cv⟩ := b h.1.2
  let R := O.toSubring
  refine ⟨R.mul_mem mx my, x*v+u*(y+σ 3^6*v),R.add_mem (R.mul_mem mx mv)
    (R.mul_mem mu (R.add_mem my (R.mul_mem (R.pow_mem (e.integral _) _) mv))),?_⟩
  convert cu.mul cv using 1
  ring

noncomputable def chop : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun n c _ rest => if digit n 3 < 6 then .node n c rest else rest)

noncomputable def trim (p : Data) : Data := {p with p := chop p.p}

theorem high (e : Env O σ) (n : ℕ) (bad : ¬ digit n 3 < 6) :
    ∃ a ∈ O, value σ n = σ 3 ^ 6 * a := by
  let f : ℕ → K := fun j => σ j ^ digit n j
  let s := (Finset.range 62).erase 3
  have ms : ∏ j ∈ s, f j ∈ O :=
    O.toSubring.prod_mem fun i _ => O.toSubring.pow_mem (e.integral i) _
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt bad)
  refine ⟨σ 3^k * ∏ j ∈ s, f j,O.toSubring.mul_mem (O.toSubring.pow_mem (e.integral _) _) ms,?_⟩
  unfold value
  rw [←Finset.mul_prod_erase _ _ (show 3 ∈ Finset.range 62 by decide),hk,pow_add,mul_assoc]
 
theorem chop_spec (e : Env O σ) (r : Raw) (d : ℕ) (c : r.cap d) :
    (chop r).cap d ∧ ∃ a ∈ O, (chop r).meaning σ = r.meaning σ + σ 3^6*a := by
  induction r with
  | nil => exact ⟨trivial,0,O.zero_mem,by rw [mul_zero,add_zero];rfl⟩
  | node n z r ih =>
    obtain ⟨ca,u,mu,eq⟩ := ih c.2
    change (if digit n 3 < 6 then Raw.node n z (chop r) else chop r).cap d ∧
      ∃ a ∈ O, (if digit n 3 < 6 then Raw.node n z (chop r) else chop r).meaning σ = _
    split
    · exact ⟨⟨c.1,ca⟩,u,mu,by rw [Raw.mn,Raw.mn,eq,add_assoc]⟩
    · rename_i no
      obtain ⟨v,mv,hv⟩ := high e n no
      refine ⟨ca,u-z*v,O.toSubring.sub_mem mu (O.toSubring.mul_mem (intCast_mem O.toSubring _) mv),?_⟩
      rw [Raw.mn,hv,eq]
      ring

theorem Mod.trimmed (a : Mod O σ x p) (e : Env O σ) : Mod O σ x (trim p) := by
  intro h
  obtain ⟨mx,u,mu,cu⟩ := a h
  obtain ⟨ns,cap,eq⟩ := cu h
  obtain ⟨c,v,mv,hv⟩ := chop_spec e _ _ cap
  have ms : (p.s:K)⁻¹ ∈ O := by simpa only [map_inv₀,map_natCast] using e.co ((p.s:ℂ)⁻¹)
  refine ⟨mx,u+v*(p.s:K)⁻¹*((basis σ)⁻¹)^p.d,O.toSubring.add_mem mu
    (O.toSubring.mul_mem (O.toSubring.mul_mem mv ms) (O.toSubring.pow_mem e.unit _)),fun _ => ⟨ns,c,?_⟩⟩
  have sn : (p.s:K) ≠ 0 := Nat.cast_ne_zero.mpr ns
  have bn := e.nz
  unfold trim
  dsimp only
  rw [hv,eq,inv_pow]
  field_simp
  ring

theorem Mod.finish (a : Mod O σ x p) (e : Env O σ) (check : zeroCheck p = true) :
    ∃ u ∈ O, x = σ 3^6*u := by
  obtain ⟨_,u,mu,cu⟩ := a (Bool.and_eq_true_iff.mp check).1
  have h := zero_spec cu e.nz check
  exact ⟨-u,O.toSubring.neg_mem mu,by rw [mul_neg];exact eq_neg_of_add_eq_zero_left h⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

