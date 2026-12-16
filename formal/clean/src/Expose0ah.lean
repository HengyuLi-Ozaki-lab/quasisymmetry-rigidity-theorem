import Locus0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}
open EndW0r Time0s Time0t
variable {z : K} {a b l p q rk κ ξ J d v C D T : ResidueField O}

variable {n : ℕ}
theorem Strip.xjets (g : Strip h O e i z n ι ξ T J d v C D) (r : Remaining)
    (j : ℕ) : Image O (values g r) (e^(j+1)*δ^[j] (X h))
    (sweep (.atom 12) (runCode (.neg (.div (.atom 13) (.lit 2)))) j) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let ρ := values g r
  have nz : basis ρ≠0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have eq := eval_spec ρ nz (.neg (.div (.atom 13) (.lit 2)))
  change Correct ρ (-(d/((2:ℕ):ResidueField O))) _ at eq
  rw [Nat.cast_ofNat] at eq
  rw [pow_succ']
  exact jets g.toLocus g.me g.ne (ShearGc.xmem h)
    (by rw [mul_div_cancel_left₀ _ g.ne];exact g.re) g.rx eq (Correct.atom ρ 12) rfl j

theorem Strip.vjets (g : Strip h O e i z n ι ξ T J d v C D) (r : Remaining)
    (j : ℕ) : Image O (values g r) (scaler (k h) e z*e^j*δ^[j] (Vt h i))
    (sweep ((PackT.Data.atom 16).plus (PackT.Data.atom 13).neg) (.atom 15) j) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let ρ := values g r
  have mg : scaler (k h) e z∈intrinsic h :=
    mul_mem (mul_mem (zpow_mem (intrinsic_jets h 0).1 _) (zpow_mem g.me _)) (zpow_mem g.mz _)
  have ng : scaler (k h) e z≠0 := mul_ne_zero
    (mul_ne_zero (zpow_ne_zero _ nk) (zpow_ne_zero _ g.ne)) (zpow_ne_zero _ g.nz)
  have hd : Correct ρ (D-d) ((PackT.Data.atom 16).plus (PackT.Data.atom 13).neg) := by
    rw [sub_eq_add_neg]
    exact (Correct.atom ρ 16).plus (Correct.atom ρ 13).neg
  exact jets g.toLocus mg ng g.mv g.dy g.qt (Correct.atom ρ 15) hd rfl j

theorem Strip.lift (g : Strip h O e i z n ι ξ T J d v C D) (r : Remaining)
    (van : n≠0 → m.lam=0 ∧ r.p₂ 1=0) (j : ℕ) (hj : j<62) :
    Image O (values g r) (k h^kp n j*e^ep j*z^zp j*mask (shifted h r i) j) (deck j) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let ρ := values g r
  by_cases low : j<41
  · by_cases h0 : j=0
    · subst j
      rw [show kp n 0= -1 by simp only [kp,bias];split <;> rfl]
      change Image O ρ (k h^(-1:ℤ)*e^(0:ℤ)*z^(0:ℤ)*k h) (.lit 1)
      rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
      exact ⟨_, Reduces.one O,by simpa only [Nat.cast_one] using Correct.lit ρ 1⟩
    by_cases good : 2≤j ∧ j≤8
    · obtain ⟨lo,hi⟩ := good
      have eq : kp n j=0 ∨ (j=4 ∨ j=7) ∧ n≠0 := by
        by_cases special : j=4 ∨ j=7
        · by_cases nv : n=0
          · left;subst n;interval_cases j <;> rfl
          exact Or.inr ⟨special,nv⟩
        left
        rw [kp,bias,if_neg special,ite_self]
        interval_cases j <;> rfl
      rw [show ep j=0 by interval_cases j <;> rfl,show zp j=0 by interval_cases j <;> rfl,
        zpow_zero,zpow_zero,mul_one,mul_one]
      have reg (u : ℝ) (t : ℕ) (pr : ρ t=label g.co u) :
          Image O ρ (realInclusion u) (.atom t) :=
        ⟨label g.co u,g.co.specialize _,by rw [←pr];exact Correct.atom _ _⟩
      rcases eq with hz | ⟨hj0,hn⟩
      · rw [hz,zpow_zero,one_mul]
        interval_cases j
        · exact reg m.a 2 rfl
        · exact reg m.b 3 rfl
        · exact reg m.lam 4 rfl
        · exact reg r.K₀ 5 rfl
        · exact reg (r.p₂ 0) 6 rfl
        · exact reg (r.p₂ 1) 7 rfl
        · exact reg (r.p₂ 2) 8 rfl
      have zero : mask (shifted h r i) j=0 := by
        obtain ⟨p1,p2⟩ := van hn
        rcases hj0 with rfl|rfl
        · change realInclusion m.lam=0;rw [p1,map_zero]
        · change realInclusion (r.p₂ 1)=0;rw [p2,map_zero]
      rw [zero,mul_zero]
      have z0 : ρ j=0 := by
        obtain ⟨p1,p2⟩ := van hn
        rcases hj0 with rfl|rfl
        · change label g.co m.lam=0;rw [p1,label,Complex.ofReal_zero,map_zero]
        · change label g.co (r.p₂ 1)=0;rw [p2,label,Complex.ofReal_zero,map_zero]
      refine ⟨0,Reduces.zero O,?_⟩
      have decl : deck j=.atom j := by interval_cases j <;> rfl
      rw [decl,←z0]
      exact Correct.atom ρ j
    have md : deck j=.bad := by
      simp only [deck,if_neg h0,if_neg (show j≠41 by omega),if_pos (show j<42 by omega),if_neg good]
    rw [md]
    by_cases mid : 9≤j ∧ j≤16
    · obtain ⟨lo,hi⟩ := mid
      have zero : kp n j=0 := by
        simp only [kp,bias,if_neg (show ¬(j=4 ∨ j=7) by omega),ite_self]
        interval_cases j <;> rfl
      rw [zero,show ep j=0 by interval_cases j <;> rfl,show zp j=0 by interval_cases j <;> rfl,
        zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,one_mul]
      have keep0 : mask (shifted h r i) j∈O := by
        interval_cases j
        · exact g.co (r.m₂ 0:ℂ)
        · exact g.co (r.m₂ 1:ℂ)
        · exact g.co (r.m₂ 2:ℂ)
        · exact g.co (r.f₃ 0:ℂ)
        · exact g.co (r.f₃ 1:ℂ)
        · exact g.co (r.f₃ 2:ℂ)
        · exact g.co (r.f₃ 3:ℂ)
        · exact g.co (r.n₂:ℂ)
      exact ⟨_,Reduces.self (⟨_,keep0⟩:O),by intro h;contradiction⟩
    have mk : mask (shifted h r i) j=0 := by
      unfold mask keep
      rw [if_neg (by rw [decide_eq_true_eq];omega)]
    rw [mk,mul_zero]
    exact ⟨0,Reduces.zero O,by intro h;contradiction⟩
  have ok : mask (shifted h r i) j=shifted h r i j := by
    unfold mask keep
    rw [if_pos (by rw [decide_eq_true_eq];omega)]
  have bias0 : kp n j=wt (-1) 0 (-2) j := by
    simp only [kp,bias,if_neg (show ¬(j=4 ∨ j=7) by omega),ite_self]
  rw [ok,bias0]
  by_cases h41 : j=41
  · subst j
    change Image O ρ (k h^(0:ℤ)*e^(1:ℤ)*z^(0:ℤ)*ShearGd.Z h i) (PackT.Data.atom 14).neg
    rw [zpow_zero,zpow_one,zpow_zero,one_mul,mul_one]
    exact ⟨_,g.rz,(Correct.atom ρ 14).neg⟩
  simp only [ep,zp,wt,if_neg (show j≠0 by omega),if_neg low,if_neg h41,
    deck,if_neg (show ¬j<42 by omega),shifted]
  by_cases lt : j<52
  · simp only [if_pos lt,if_neg (show ¬(52≤j∧j<62) by omega),symbolW0q,
      if_neg low,if_neg h41,zero_mul,one_mul,zpow_zero,mul_one,show j-41=j-42+1 by omega,zpow_natCast]
    exact g.xjets r _
  simp only [if_neg lt,if_pos (show 52≤j∧j<62 by omega),zero_mul,one_mul,add_zero]
  rw [zpow_add₀ g.ne,zpow_natCast]
  convert g.vjets r (j-52) using 1
  unfold scaler
  ring

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
