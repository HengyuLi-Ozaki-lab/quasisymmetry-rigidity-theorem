import Fit138
import Scale138
import Linear138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ : K}
    {σ : ℕ → K} {aa y d : ResidueField O}

theorem finish138 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Base138 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (rd : Reduces O (σ 10) y) (ny : y ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :
    False := by
  classical
  letI : CharZero (ResidueField O) := co.characteristic
  let S : Finset K := {varX138.eval σ,varV138.eval σ,varU138.eval σ,varF138.eval σ,varL138.eval σ,varY138.eval σ,varZ138.eval σ}
  have nz : varZ138.eval σ ≠ 0 := by
    change σ 13 * (σ 13 * (σ 9 * ((4:ℤ):K))) ≠ 0
    exact mul_ne_zero c.nz (mul_ne_zero c.nz (mul_ne_zero c.ng ((coef136 co 4).nonzero (by norm_num))))
  obtain ⟨s,ms,ns,dom⟩ := scale138 (O:=O) S ⟨varZ138.eval σ,by simp only [S,Finset.mem_insert,Finset.mem_singleton,eq_self,or_true],nz⟩
  have b : Bound138 O σ s := by
    constructor <;> apply dom <;> simp [S]
  have pc := fitC138 co c b
  have ph := fitH138 co c b
  have pg := fitG138 co c b
  rw [zp,mul_zero,zero_sub] at pc
  rw [zh,mul_zero,zero_sub] at ph
  rw [zg,mul_zero,zero_sub] at pg
  have pos {x : K} (p : Tiny134 O s (-x)) : Tiny134 O s x := by
    unfold Tiny134 at *
    rw [neg_div] at p
    simpa only [neg_neg,neg_zero] using p.neg
  have eH := Tiny134.unit138 co 3 (by decide) (pos ph)
  have eG := (pos pg).cancel ((coef136 co 12).mul ra) (mul_ne_zero (by norm_num) na)
  have step (p q : Form65) (good : good131 p = true)
      (f : Tiny134 O s ((diff131 drive131 p).eval σ - q.eval σ)) :
      Step138 h O s ρ (p.eval σ) (q.eval σ) := by
    rw [← diff_spec131 law p good] at f
    exact ⟨intrinsic131 h mi p,f⟩
  obtain ⟨cx,cv,cu,cf,cl,cy,cp⟩ := linear138 (s:=s) (ρ:=ρ)
    (X:=varX138.eval σ) (V:=varV138.eval σ) (U:=varU138.eval σ) (F:=varF138.eval σ) (L:=varL138.eval σ) (Y:=varY138.eval σ) (P:=varP138.eval σ) (R:=varR138.eval σ) (J:=varJ138.eval σ)
    co tan nd scale (pos pc) eH eG
    (step varX138 linX138 goodX138 (fitX138 co c b))
    (step varV138 linV138 goodV138 (fitV138 co c b))
    (step varU138 linU138 goodU138 (fitU138 co c b))
    (step varY138 linY138 goodY138 (fitY138 co c b))
    (step varP138 linP138 goodP138 (fitP138 co c b))
    (step varR138 linR138 goodR138 (fitR138 co c b))
    (step varJ138 linJ138 goodJ138 (fitJ138 co c b))
    (fun p => wipe138 c (zero138 ra na rd ny p))
  have cz := zero138 ra na rd ny cp
  have small : ∀ x ∈ S, Tiny134 O s x := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have q := small s ms
  unfold Tiny134 at q
  rw [div_self ns] at q
  exact one_ne_zero ((Reduces.one O).unique q)

end QSR.Integration.Ord.AxisField.Lower
