import FinalAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ


variable {s t : K} {σ : ℕ → K} {q : ℕ}

noncomputable def under (q a b i : ℕ) : Bool :=
  let n := count q i 62
  let j := count 1 i 62
  decide (n < a ∧ j ≤ b)

noncomputable def allSmall (q a b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z => under q a b i && z)

noncomputable def test (q a b : ℕ) (p : PackT.Data) : Bool := p.ok && allSmall q (a+p.d) (b+p.d) p.p

structure Box (O : ValuationSubring K) (s t : K) (q : ℕ) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  sm : Reduces O s 0
  tm : t ∈ O
  unit : (s*t*basis σ)⁻¹∈O
  nz : s*t*basis σ ≠ 0
  bounds : ∀ i : ℕ, i < 62 → s ^ weight q i * t ^ weight 1 i * σ i ∈ O

theorem Box.mono (g : Box O s t q σ) (n : ℕ) :
    s ^ count q n 62 * t ^ count 1 n 62 * PackT.value σ n ∈ O := by
  have f (j : ℕ) (hj : j ≤ 62) :
      s ^ count q n j * t ^ count 1 n j * (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ O := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change s ^ (0:ℕ) * t ^ (0:ℕ) * 1 ∈ O
      rw [pow_zero,pow_zero,one_mul,mul_one]
      exact O.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change s ^ (count q n j + weight q j * digit n j) *
        t ^ (count 1 n j + weight 1 j * digit n j) * _ ∈ O
      have z := O.pow_mem (g.bounds j hj) (digit n j)
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at z
      rw [pow_add,pow_add]
      convert O.toSubring.mul_mem (ih (Nat.le_of_succ_le hj)) z using 1
      ring
  exact f 62 le_rfl

theorem Box.small (g : Box O s t q σ) (n a b : ℕ) (c : ℤ)
    (u : under q a b n=true) : Reduces O (s^a*t^b*((c:K)*PackT.value σ n)) 0 := by
  unfold under at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨sm,lb⟩ := u
  have la := sm.le
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring c) (g.mono n)
  have f : Reduces O (s^(a-count q n 62)*t^(b-count 1 n 62)) 0 := by
    have st := g.sm.pow (a-count q n 62)
    rw [zero_pow (Nat.sub_pos_of_lt sm).ne'] at st
    exact smulW1f st (O.pow_mem g.tm (b-count 1 n 62))
  convert smulW1f f v using 1
  calc
    _ = (s^(a-count q n 62)*s^count q n 62)*(t^(b-count 1 n 62)*t^count 1 n 62)*
          ((c:K)*PackT.value σ n) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel la,Nat.sub_add_cancel lb]
    _ = _ := by ring

theorem Box.raw (g : Box O s t q σ) (a b : ℕ) (p : Raw)
    (u : allSmall q a b p = true) : Reduces O (s^a*t^b*p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_*(0:K)) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node n c p ih =>
    change (under q a b n && allSmall q a b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    simpa only [zero_add] using (g.small n a b c l).add (ih r)

theorem Box.transfer (g : Box O s t q σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : test q a b p = true) : Reduces O (s^a*t^b*v) 0 := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have f := g.raw (a+p.d) (b+p.d) p.p all
  rw [eq] at f
  have z := smulW1f f (O.toSubring.mul_mem (O.pow_mem g.unit p.d) inv)
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have ht := right_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have hi := right_ne_zero_of_mul g.nz
  convert z using 1
  rw [pow_add,pow_add,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  rw [mul_pow,mul_pow]
  ring


theorem physical (r : Remaining) (g : TangentT1 h O) (co : ConstantsIn O)
    (mw : W h ∈ O) (sm : Reduces O s 0) (tm : t∈O)
    (sk : s*t*k h=1) (tz : s^q*t*torque h∈O) :
    Box O s t q (symbolW0q h r) := by
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨co,sm,tm,?_,mul_ne_zero (left_ne_zero_of_mul (sk.symm ▸ one_ne_zero : s*t*k h ≠ 0)) (basis_ne h r),?_⟩
  · change (s*t*(k h*realInclusion m.a))⁻¹∈O
    rw [←mul_assoc,sk,one_mul]
    exact ia
  have kg (n : ℕ) : s^1*t^1*δ^[n] (k h)∈O := by
    rw [pow_one,pow_one]
    exact growing (z:=k h) g (intrinsic_jets h 0).1 (by rw [sk];exact O.one_mem) n
  have jg (n : ℕ) : s^0*t^0*δ^[n] (j h)∈O := by
    rw [shear] at mw
    have j0 := O.toSubring.mul_mem ia mw
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (_*j h) ∈ O.toSubring at j0
    rw [inv_mul_cancel_left₀ na] at j0
    exact growing g (intrinsic_jets h 0).2 (by rw [pow_zero,pow_zero,one_mul,one_mul];exact j0) n
  have wg : s^0*t^0*W h∈O := by rw [pow_zero,pow_zero,one_mul,one_mul]; exact mw
  have re (x : ℝ) : s^0*t^0*realInclusion x∈O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]; exact co (x:ℂ)
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have xg (n : ℕ) : s^0*t^0*δ^[n] (X h)∈O := growing g (l (first_coords h).2.2.2)
    (by rw [pow_zero,pow_zero,one_mul,one_mul];exact g.1) n
  have tg (n : ℕ) : s^q*t^1*δ^[n] (torque h)∈O := growing (z:=torque h) g (torsion_mem h)
    (by rw [pow_one]; exact tz) n
  intro i hi
  interval_cases i
  · exact kg 0
  · exact jg 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kg 1
  · exact kg 2
  · exact kg 3
  · exact kg 4
  · exact kg 5
  · exact kg 6
  · exact jg 1
  · exact jg 2
  · exact jg 3
  · exact jg 4
  · exact jg 5
  · exact jg 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kg 7
  · exact jg 7
  · exact re (r.f₄ 0)
  · exact re (r.f₄ 1)
  · exact re (r.f₄ 2)
  · exact re (r.f₄ 3)
  · exact re (r.f₄ 4)
  · exact wg
  · exact xg 0
  · exact xg 1
  · exact xg 2
  · exact xg 3
  · exact xg 4
  · exact xg 5
  · exact xg 6
  · exact xg 7
  · exact xg 8
  · exact xg 9
  · exact tg 0
  · exact tg 1
  · exact tg 2
  · exact tg 3
  · exact tg 4
  · exact tg 5
  · exact tg 6
  · exact tg 7
  · exact tg 8
  · exact tg 9



end SmallAB
end QSR.Integration.Ord.AxisField.Lower
