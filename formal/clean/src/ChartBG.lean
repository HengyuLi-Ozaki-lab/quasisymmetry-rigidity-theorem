import DataBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ ω : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

noncomputable def postBG (σ : ℕ → K) (ρ : K) := σ 9*σ 14/ρ^2
noncomputable def midBG (σ : ℕ → K) (ρ : K) := 8*σ 2*σ 0*σ 14*σ 13/ρ
noncomputable def endBG (σ : ℕ → K) (ρ : K) := 4*σ 12/ρ^2
noncomputable def epsBG (σ : ℕ → K) (ρ : K) :=
  midBG σ ρ-4+16*postBG σ ρ-32*ρ*postBG σ ρ
noncomputable def etaBG (σ : ℕ → K) (ρ : K) :=
  let A := postBG σ ρ
  endBG σ ρ-8*A+ρ*(16*A^2+40*A*(1-4*A)*(σ 1/σ 14))

noncomputable def localBG (σ : ℕ → K) (ρ : K) (j : ℕ) :=
  if j=9 then postBG σ ρ else if j=10 then ρ else if j=11 then epsBG σ ρ else
  if j=12 then etaBG σ ρ else if j=13 then σ 1/σ 14 else σ j

noncomputable def liftBG (j : ℕ) : Form65 :=
  if j=9 then .mul (.atom 9) (.atom 14) else
  if j=10 then .atom 10 else
  if j=12 then .mul (.lit 4) (.atom 12) else
  if j=13 then .mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 0)) (.atom 14)) (.atom 13) else
  if j<9 ∨ j=14 then .atom j else .lit 0

noncomputable def warpBG (j : ℕ) : Form65 :=
  if j=1 then (.mul (.lit (1)) (.mul (.atom 13) (.atom 14))) else
  if j=9 then (.mul (.lit (1)) (.atom 9)) else
  if j=10 then (.lit (1)) else
  if j=11 then (.lit (0)) else
  if j=12 then (.add (.add (.mul (.mul (.lit (160)) (powHW1j (.atom 9) 2)) (.mul (.atom 10) (.atom 13)))
    (.mul (.lit (-16)) (.mul (powHW1j (.atom 9) 2) (.atom 10))))
    (.add (.mul (.mul (.lit (-40)) (.atom 9)) (.mul (.atom 10) (.atom 13)))
    (.add (.mul (.lit (8)) (.atom 9))
    (.mul (.lit (1)) (.atom 12))))) else
  if j=13 then (.add (.add (.mul (.lit (32)) (.mul (.atom 9) (.atom 10)))
    (.mul (.lit (-16)) (.atom 9)))
    (.add (.mul (.lit (1)) (.atom 11))
    (.lit (4)))) else
  if j<9 ∨ j=14 then .atom j else .lit 0

theorem readWarpBG (e : σ 10=ρ) (nr : ρ≠0) (nt : σ 14≠0) (j : ℕ) :
    (liftBG j).eval σ=ρ^wt j*(warpBG j).eval (localBG σ ρ) := by
  have vv : localBG σ ρ 9=postBG σ ρ := rfl
  have vr : localBG σ ρ 10=ρ := rfl
  have ve : localBG σ ρ 11=epsBG σ ρ := rfl
  have vz : localBG σ ρ 12=etaBG σ ρ := rfl
  have vl : localBG σ ρ 13=σ 1/σ 14 := rfl
  have vt : localBG σ ρ 14=σ 14 := rfl
  by_cases le : j<15
  · interval_cases j <;>
      simp [liftBG,warpBG,wt,powHW1j_eval,atom_evalHW1j,lit_evalHW1j,mul_evalHW1j,add_evalHW1j,
        vv,vr,ve,vz,vl,vt,e] <;> first | rfl | (unfold localBG;norm_num) | skip
    all_goals norm_num [epsBG,etaBG,localBG]
    all_goals first
      | (have eq : 4*σ 12=ρ^2*endBG σ ρ := by unfold endBG;rw [mul_comm (ρ^2),div_mul_cancel₀ _ (pow_ne_zero 2 nr)]
         linear_combination eq)
      | (have eq : 8*σ 2*σ 0*σ 14*σ 13=ρ*midBG σ ρ := by unfold midBG;rw [mul_comm ρ,div_mul_cancel₀ _ nr]
         linear_combination eq)
      | (unfold postBG;rw [mul_comm (ρ^2),div_mul_cancel₀ _ (pow_ne_zero 2 nr)])
      | (rw [div_mul_cancel₀ _ nt])
  · rw [liftBG,warpBG]
    split_ifs <;> first | omega | simp only [lit_evalHW1j,Int.cast_zero,mul_zero]

noncomputable def degreeBG : Form65 → ℕ :=
  @Form65.rec (fun _ => ℕ) (fun _ => 0) wt
    (fun _ _ x _ => x) (fun _ _ x y => x+y)
noncomputable def gradedBG : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun p q x y => x && y && decide (degreeBG p=degreeBG q))
    (fun _ _ x y => x && y)

theorem warpHom (e : σ 10=ρ) (nr : ρ≠0) (nt : σ 14≠0) (p : Form65)
    (ok : gradedBG p=true) :
    (mapForm liftBG p).eval σ =
      ρ^degreeBG p*(mapForm warpBG p).eval (localBG σ ρ) := by
  induction p with
  | lit n => change (n:K) = ρ^0*(n:K);rw [pow_zero,one_mul]
  | atom j => exact readWarpBG e nr nt j
  | add f g a b =>
    obtain ⟨v,d⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp v
    have eq : degreeBG f=degreeBG g := of_decide_eq_true d
    change (mapForm liftBG f).eval σ+(mapForm liftBG g).eval σ=
      ρ^degreeBG f*((mapForm warpBG f).eval (localBG σ ρ)+(mapForm warpBG g).eval (localBG σ ρ))
    rw [a u,b w,eq,mul_add]
  | mul f g a b =>
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp ok
    change (mapForm liftBG f).eval σ*(mapForm liftBG g).eval σ=
      ρ^(degreeBG f+degreeBG g)*((mapForm warpBG f).eval (localBG σ ρ)*(mapForm warpBG g).eval (localBG σ ρ))
    rw [a u,b w,pow_add,mul_mul_mul_comm]

noncomputable def liftedBG (p q r : Form65) : Form65 :=
  .add (mapForm liftBG p) (.add (mapForm liftBG q) (mapForm liftBG r))
noncomputable def reducedBG (p q r : Form65) : Form65 :=
  .add (mapForm warpBG p) (.add (.mul (.atom 10) (mapForm warpBG q))
    (.mul (powHW1j (.atom 10) 2) (mapForm warpBG r)))

noncomputable def sizeBG : Form65 :=
  .mul (.lit 32768) (.mul (.atom 2) (powHW1j (.atom 14) 3))

noncomputable def testedBG (f p q r : Form65) (n : ℕ) :=
  (gradedBG p && decide (degreeBG p=n)) &&
  (gradedBG q && decide (degreeBG q=n+1)) &&
  (gradedBG r && decide (degreeBG r=n+2)) &&
  check dblBB 9 0 (n+2) (subHW1j (.mul sizeBG f) (liftedBG p q r))

theorem scaleBG {f p q r : Form65} {n : ℕ} (a : SourceBG h O η ρ σ)
    (e : σ 10=ρ) (small : Tiny134 O ((ρ^2)^5) (f.eval σ))
    (le : n+2 ≤ 10) (test : testedBG f p q r n=true) :
    Tiny134 O (ρ^2) ((reducedBG p q r).eval (localBG σ ρ)) := by
  simp only [testedBG,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨p₀,p₁⟩,⟨q₀,q₁⟩⟩,⟨r₀,r₁⟩⟩,v⟩ := test
  have b := (squareFrame a.stage a.nr a.sr).sound v
  rw [pow_zero,one_mul,subHW1j_eval,mul_evalHW1j] at b
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le le
  have s := small.mul (member131 a.stage.mem sizeBG)
  rw [←pow_mul,show 2*5=10 from rfl,ek,add_comm _ k,pow_add] at s
  have u := (s.drop (O.pow_mem (as_member a.sr) k) (pow_ne_zero _ a.nr)).right140 b
  obtain ⟨_,rt,nt⟩ := a.stage.t
  have nx := rt.nonzero nt
  have eq : (liftedBG p q r).eval σ=ρ^n*(reducedBG p q r).eval (localBG σ ρ) := by
    rw [liftedBG,add_evalHW1j,add_evalHW1j,warpHom e a.nr nx _ p₀,
      warpHom e a.nr nx _ q₀,warpHom e a.nr nx _ r₀,p₁,q₁,r₁,
      reducedBG,add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j]
    rw [show localBG σ ρ 10=ρ from rfl,pow_succ,pow_add]
    ring
  unfold Tiny134 at u
  rwa [eq,pow_add,mul_div_mul_left _ _ (pow_ne_zero _ a.nr)] at u

end QSR.Integration.Ord.AxisField.Lower.OriginAS
