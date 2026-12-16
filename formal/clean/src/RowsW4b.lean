import JointCases145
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

noncomputable def RowsW4b (O : ValuationSubring K) (σ : ℕ → K) (s : K) : Prop :=
  Tiny134 O s (outCW4a.eval σ) ∧ Tiny134 O s (outHW4a.eval σ) ∧
  Tiny134 O s (outDW4a.eval σ) ∧ Tiny134 O s (jQW4a.eval σ) ∧ Tiny134 O s (jRW4a.eval σ)

theorem rowsW4b (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Base139 O σ)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0)
    {s : K} (b : BoundW4a O σ s) : RowsW4b O σ s := by
  have from_zero (p : Form65) (e : p.eval σ = 0) : Tiny134 O s (((4:ℤ):K)*p.eval σ) := by
    rw [e,mul_zero]
    exact Tiny134.zero140 O _
  have eC := (from_zero fullP133 zp).right140 (fitCW4a co c b)
  have eH := (from_zero fullH133 zh).right140 (fitHW4a co c b)
  have eG := (from_zero fullG133 zg).right140 (fitGW4a co c b)
  have step (p q : Form65) (good : good131 p = true)
      (f : Tiny134 O s ((diff131 drive131 p).eval σ - q.eval σ))
      (e : Tiny134 O s (p.eval σ)) : Tiny134 O s (q.eval σ) := by
    rw [← diff_spec131 law p good] at f
    exact (e.rate tan nd scale (intrinsic131 h mi p)).right140 f
  have eD := step outCW4a outDW4a goodDW4a (fitDW4a co c b) eC
  have mix (n : ℤ) (p q r : Form65) {f : Form65} (e : Tiny134 O s (f.eval σ)) :
      Tiny134 O s ((Form65.add (.mul (.lit n) f)
        (combine140 p q r outCW4a outHW4a outDW4a)).eval σ) :=
    (e.num n).add (combine_small140 c p q r eC eH eD)
  have iQ : Tiny134 O s (inQW4a.eval σ) := by
    unfold inQW4a
    exact mix _ _ _ _ eG
  have eQ := iQ.right140 (fitQW4a co c b)
  have eJ := step outQW4a outJW4a goodJW4a (fitJW4a co c b) eQ
  have iR : Tiny134 O s (inRW4a.eval σ) := by
    unfold inRW4a
    exact mix _ _ _ _ eJ
  have eR := iR.right140 (fitRW4a co c b)
  have eK := step outRW4a outKW4a goodKW4a (fitKW4a co c b) eR
  have iT : Tiny134 O s (inTW4a.eval σ) := by
    unfold inTW4a
    exact mix _ _ _ _ eK
  have eT := iT.right140 (fitTW4a co c b)
  have iL : Tiny134 O s (inLW4a.eval σ) := by
    unfold inLW4a
    exact combine_small140 c _ _ _ eQ eR eT
  have eL := iL.right140 (fitLW4a co c b)
  have eY := step outLW4a outYW4a goodYW4a (fitYW4a co c b) eL
  refine ⟨eC,eH,eD,?_,?_⟩
  · unfold jQW4a
    exact combine_small140 c _ _ _ eQ eL eY
  · unfold jRW4a
    exact combine_small140 c _ _ _ eR eL eY

end QSR.Integration.Ord.AxisField.Lower
