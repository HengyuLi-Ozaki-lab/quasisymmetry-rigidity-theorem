import Linear139
import Fit139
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

theorem obtain139 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :

    ∀ (s : K), Bound139 O σ s →
      Tiny134 O s (varM139.eval σ) ∧ Tiny134 O s (varN139.eval σ) ∧
      Tiny134 O s (varX139.eval σ+varV139.eval σ) ∧
      Tiny134 O s (3*varX139.eval σ-2*varB139.eval σ-2*varR139.eval σ-varJ139.eval σ) ∧
      (Tiny134 O s (varB139.eval σ) → Tiny134 O s (varR139.eval σ) →
       Tiny134 O s (varJ139.eval σ) →
       Tiny134 O s (varU139.eval σ) ∧ Tiny134 O s (varF139.eval σ) ∧
        Tiny134 O s (varL139.eval σ)) := by
  intro s b
  letI : CharZero (ResidueField O) := co.characteristic
  have pc := fitC139 co c b
  have ph := fitH139 co c b
  have pg := fitG139 co c b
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
  exact linear139 (s:=s) (ρ:=ρ)
    (U:=varU139.eval σ) (F:=varF139.eval σ) (L:=varL139.eval σ) (M:=varM139.eval σ) (N:=varN139.eval σ) (X:=varX139.eval σ) (V:=varV139.eval σ) (B:=varB139.eval σ) (R:=varR139.eval σ) (J:=varJ139.eval σ)
    co tan nd scale (pos pc) eH eG
    (step varU139 linU139 goodU139 (fitU139 co c b))
    (step varM139 linM139 goodM139 (fitM139 co c b))
    (step varN139 linN139 goodN139 (fitN139 co c b))
    (step varX139 linX139 goodX139 (fitX139 co c b))
    (step varV139 linV139 goodV139 (fitV139 co c b))
    (step varB139 linB139 goodB139 (fitB139 co c b))
    (step varR139 linR139 goodR139 (fitR139 co c b))
    (step varJ139 linJ139 goodJ139 (fitJ139 co c b))

end QSR.Integration.Ord.AxisField.Lower
