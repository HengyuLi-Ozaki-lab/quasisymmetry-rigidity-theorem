import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAQ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

variable {σ : ℕ → K} {x : K} {u : PackT.Data}

noncomputable def keep : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun m a _ r => if digit m 5 = 0 ∧ digit m 11 = 0 then .node m a r else r)

noncomputable def low (p : PackT.Data) : PackT.Data := {p with p := keep p.p}

theorem high5 (e : Env O σ) (m j : ℕ) (hj : j<62)
    (bad : digit m j ≠ 0) (r : Reduces O (σ j) 0) :
    Reduces O (PackT.value σ m) 0 := by
  let f : ℕ → K := fun i => σ i ^ digit m i
  have a : ∏ i ∈ (Finset.range 62).erase j, f i ∈ O :=
    O.toSubring.prod_mem fun i _ => O.toSubring.pow_mem (e.integral i) _
  have b := r.pow (digit m j)
  rw [zero_pow bad] at b
  unfold PackT.value
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]
  exact smulW1f b a

theorem keep_spec (e : Env O σ) (z5 : Reduces O (σ 5) 0) (z11 : Reduces O (σ 11) 0)
    (r : Raw) (k : ℕ) (cap : r.cap k) :
    (keep r).cap k ∧ Reduces O (r.meaning σ - (keep r).meaning σ) 0 := by
  induction r with
  | nil => exact ⟨trivial,by change Reduces O (0-0) 0;rw [sub_zero];exact Reduces.zero O⟩
  | node m a r ih =>
    obtain ⟨b,d⟩ := ih cap.2
    change (if digit m 5 = 0 ∧ digit m 11 = 0 then Raw.node m a (keep r) else keep r).cap k ∧
      Reduces O ((Raw.node m a r).meaning σ -
        (if digit m 5 = 0 ∧ digit m 11 = 0 then Raw.node m a (keep r) else keep r).meaning σ) 0
    split
    · exact ⟨⟨cap.1,b⟩,by rwa [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]⟩
    · rename_i bad
      have a0 : Reduces O (PackT.value σ m) 0 := by
        by_cases u : digit m 5 = 0
        · exact high5 e m 11 (by decide) (fun k => bad ⟨u,k⟩) z11
        · exact high5 e m 5 (by decide) u z5
      refine ⟨b,?_⟩
      rw [Raw.mn,add_sub_assoc,mul_comm]
      simpa only [zero_add] using (smulW1f a0 (intCast_mem O.toSubring a)).add d

theorem vanish (e : Env O σ) (z5 : Reduces O (σ 5) 0) (z11 : Reduces O (σ 11) 0)
    (c : Correct σ x u) (b : zeroCheck (squash (low u)) = true) : Reduces O x 0 := by
  have ok : u.ok = true := (Bool.and_eq_true_iff.mp b).1
  obtain ⟨ns,cap,eq⟩ := c ok
  obtain ⟨cap',r⟩ := keep_spec e z5 z11 _ _ cap
  have zero : (keep u.p).meaning σ = 0 := by
    have nz : (u.s:K)≠0 := Nat.cast_ne_zero.mpr ns
    have k := e.nz
    have h0 : Correct σ ((keep u.p).meaning σ/(u.s:K)/(basis σ)^u.d) (low u) := by
      intro _
      refine ⟨ns,cap',?_⟩
      change (keep u.p).meaning σ = _ * (u.s:K) * (basis σ)^u.d
      rw [mul_right_comm,div_mul_cancel₀ _ (pow_ne_zero _ k),div_mul_cancel₀ _ nz]
    have z := TestAL.flat_zero e h0 b
    exact (div_eq_zero_iff.mp ((div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ k))).resolve_right nz
  rw [zero,sub_zero,eq] at r
  have ms : (u.s:K)⁻¹ ∈ O := by simpa only [map_inv₀,map_natCast] using e.co ((u.s:ℂ)⁻¹)
  have v := smulW1f (smulW1f r (O.toSubring.pow_mem e.unit u.d)) ms
  rwa [inv_pow,mul_assoc _ ((basis σ)^u.d),mul_inv_cancel₀ (pow_ne_zero _ e.nz),mul_one,
    mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ns),mul_one] at v

end QSR.Integration.Ord.AxisField.Lower.FourthAQ
