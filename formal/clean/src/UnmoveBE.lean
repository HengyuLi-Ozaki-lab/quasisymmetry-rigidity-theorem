import NormBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}
noncomputable def off9 : Form65 :=
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 10) (.mul (.atom 14) (.add (.mul (.lit (4)) (.atom 10))
    (.lit (-8)))))))

noncomputable def off11 : Form65 :=
    (.mul (.atom 0) (.mul (.atom 2) (.mul (.atom 14) (.add (.mul (.lit (-4)) (powHW1j (.atom 10) 2))
    (.lit (16))))))

noncomputable def off12 : Form65 :=
    (.mul (.atom 0) (.mul (.atom 2) (.add (.add (.mul (.lit (-8)) (.atom 14))
    (.mul (.lit (80)) (.atom 1)))
    (.mul (.atom 10) (.add (.mul (.lit (-40)) (.atom 1))
    (.mul (.atom 14) (.add (.mul (.lit (6)) (.atom 10))
    (.lit (-8)))))))))


noncomputable def unmove (σ : ℕ → K) (j : ℕ) :=
  if j=9 then σ 9+2-σ 10-σ 13*off9.eval σ else
  if j=11 then σ 11-4+3*σ 10-σ 13*off11.eval σ else
  if j=12 then σ 12+4-2*σ 10-σ 13*off12.eval σ else
  σ j

theorem unmove_right (σ : ℕ → K) : place move (unmove σ)=σ := by
  funext j
  change (move j).eval (unmove σ)=σ j
  by_cases h : j=9
  · subst j
    simp [move,unmove,off9,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,powHW1j_eval]
    ring
  by_cases i : j=11
  · subst j
    simp [move,unmove,off11,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,powHW1j_eval]
    ring
  by_cases k : j=12
  · subst j
    simp [move,unmove,off12,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,powHW1j_eval]
    ring
  simp [move,unmove,h,i,k,atom_evalHW1j]

structure Centered (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  m : ∀ j, σ j∈O
  sq : σ 0^2= -1
  v9 : Reduces O (σ 9) (-2)
  v11 : Reduces O (σ 11) 4
  v12 : Reduces O (σ 12) (-4)
  v10 : Reduces O (σ 10) 0
  v13 : Reduces O (σ 13) 0

theorem Centered.un9 (v : Centered O σ) : Reduces O (unmove σ 9) 0 := by
  have r := ((v.v9.add (CubicI.num O 2)).sub v.v10).sub (smulW1f v.v13 (member131 v.m off9))
  simp only [Nat.cast_ofNat,neg_add_cancel,sub_zero] at r
  exact r

theorem Centered.un11 (v : Centered O σ) : Reduces O (unmove σ 11) 0 := by
  have r := ((v.v11.sub (CubicI.num O 4)).add ((CubicI.num O 3).mul v.v10)).sub
    (smulW1f v.v13 (member131 v.m off11))
  simp only [Nat.cast_ofNat,sub_self,mul_zero,add_zero,sub_zero] at r
  exact r

theorem Centered.un12 (v : Centered O σ) : Reduces O (unmove σ 12) 0 := by
  have r := ((v.v12.add (CubicI.num O 4)).sub ((CubicI.num O 2).mul v.v10)).sub
    (smulW1f v.v13 (member131 v.m off12))
  simp only [Nat.cast_ofNat,neg_add_cancel,mul_zero,sub_zero] at r
  exact r

theorem Centered.plain (v : Centered O σ) : ∀j, unmove σ j∈O := by
  intro j
  by_cases h : j=9
  · subst j; exact as_member v.un9
  by_cases i : j=11
  · subst j; exact as_member v.un11
  by_cases k : j=12
  · subst j; exact as_member v.un12
  simpa only [unmove,if_neg h,if_neg i,if_neg k] using v.m j

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
