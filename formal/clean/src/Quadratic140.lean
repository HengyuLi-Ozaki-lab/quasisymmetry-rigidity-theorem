import Fit140
import Transfer140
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

theorem quadratic140 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0)
    {s : K} (b : Bound140 O σ s) :

    Tiny134 O (s^2) (lead140.eval σ) := by
  have from_zero (p : Form65) (e : p.eval σ = 0) : Tiny134 O (s^2) (((4:ℤ):K)*p.eval σ) := by
    rw [e,mul_zero]
    exact Tiny134.zero140 O _
  have eC := (from_zero fullP133 zp).right140 (fitC140 co c b)
  have eH := (from_zero fullH133 zh).right140 (fitH140 co c b)
  have eG := (from_zero fullG133 zg).right140 (fitG140 co c b)
  have step (p q : Form65) (good : good131 p = true)
      (f : Tiny134 O (s^2) ((diff131 drive131 p).eval σ - q.eval σ))
      (e : Tiny134 O (s^2) (p.eval σ)) : Tiny134 O (s^2) (q.eval σ) := by
    rw [← diff_spec131 law p good] at f
    exact (e.rate tan nd scale (intrinsic131 h mi p)).right140 f
  have eD := step linC140 linD140 goodD140 (fitD140 co c b) eC
  have eQ := takeQ140 co c b eC eH eD ra na eG
  have eJ := step obsQ140 linJ140 goodJ140 (fitJ140 co c b) eQ
  have eR := takeR140 co c b eC eH eD eJ
  have eK := step obsR140 linK140 goodK140 (fitK140 co c b) eR
  have eT := takeT140 co c b eC eH eD eK
  exact obs_end140 co c b eQ eR eT

end QSR.Integration.Ord.AxisField.Lower
