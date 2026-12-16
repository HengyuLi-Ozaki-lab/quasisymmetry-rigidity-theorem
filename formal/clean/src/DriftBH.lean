import PairedBH
import EqMBH
import EqDMBH
import EqQBH
import EqJBH
import EqDJBH
import SecBBH
import SecCBH
import SecFBH
import ShearBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}
variable {p q r s d k : Form65}

theorem Coupled.err (a : Coupled O ρ θ σ τ) (e : vanishes (subHW1j p q) k=true) :
    p.eval τ=q.eval τ := by
  have t := a.zero e
  rwa [subHW1j_eval,sub_eq_zero] at t

theorem Coupled.transfer (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (inside : p.eval σ∈intrinsic h) (der : η*δ (p.eval σ)=d.eval σ)
    (l : DeepMotion h O η σ)
    (gq : goodAS q=true)
    (eq : vanishes (subHW1j p q) r=true) (ed : vanishes (subHW1j d (D6 q)) s=true)
    (z : check dblBB 9 0 9 q=true) (zd : check dblBB 9 0 9 (D6 q)=true)
    (b : Matched O θ (ρ^9) (p.eval σ) (p.eval τ)) :
    Matched O θ (ρ^9) (d.eval σ) (d.eval τ) := by
  have h₁ := (b.sub (a.high z)).diff
  rw [a.err eq,sub_self,sub_zero] at h₁
  have v := h₁.rate t one_ne_zero
    (show Reduces O (η/η) 1 from by rw [div_self t.ne];exact Reduces.one O)
    (sub_mem inside (prefixMem l.old.inside gq))
  rw [map_sub,mul_sub,der,diff_specAS l.drive q gq] at v
  have e := a.high zd
  rw [a.err ed]
  refine ⟨?_,e.ref⟩
  change Tiny134 O (θ*ρ^9) (d.eval σ-(D6 q).eval σ) at v
  have w := v.add e.diff
  rwa [sub_add_sub_cancel] at w

theorem Coupled.derivative (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (l : DeepMotion h O η σ) (gp : goodAS p=true) (gq : goodAS q=true)
    (eq : vanishes (subHW1j p q) r=true) (ed : vanishes (subHW1j (D6 p) (D6 q)) s=true)
    (z : check dblBB 9 0 9 q=true) (zd : check dblBB 9 0 9 (D6 q)=true)
    (b : Matched O θ (ρ^9) (p.eval σ) (p.eval τ)) :
    Matched O θ (ρ^9) ((D6 p).eval σ) ((D6 p).eval τ) :=
  a.transfer t (prefixMem l.old.inside gp) (diff_specAS l.drive p gp) l gq eq ed z zd b

theorem Coupled.transM (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (l : DeepMotion h O η σ)
    (b : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ)) :
    Matched O θ (ρ^9) (gapD.eval σ) (gapD.eval τ) := by
  have gm : goodAS ZeroBE.mSol=true := by decide +kernel
  have im : gapM.eval σ∈intrinsic h := by
    delta gapM; rw [subHW1j_eval,atom_evalHW1j]
    exact sub_mem l.old.ih (prefixMem l.old.inside gm)
  have dm : η*δ (gapM.eval σ)=gapD.eval σ := by
    delta gapM gapD; rw [subHW1j_eval,subHW1j_eval,atom_evalHW1j,atom_evalHW1j,map_sub,mul_sub,l.old.dh,
      diff_specAS l.drive _ gm]; rfl
  exact a.transfer t im dm l (by decide +kernel : goodAS fixM=true) okM okDM orderM orderDM b

theorem Coupled.transJ (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (l : DeepMotion h O η σ)
    (b : Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ)) :
    Matched O θ (ρ^9) ((D6 ZeroBE.g).eval σ) ((D6 ZeroBE.g).eval τ) :=
  a.derivative t l (by decide +kernel : goodAS ZeroBE.g=true)
    (by decide +kernel : goodAS fixJ=true) okJ okDJ orderJ orderDJ b

theorem Coupled.transB (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (l : DeepMotion h O η σ)
    (b : Matched O θ (ρ^9) (ZeroBE.b.eval σ) (ZeroBE.b.eval τ)) :
    Matched O θ (ρ^9) ((D6 ZeroBE.b).eval σ) ((D6 ZeroBE.b).eval τ) :=
  a.derivative t l (by decide +kernel : goodAS ZeroBE.b=true)
    (by decide +kernel : goodAS fixB=true) okB okDB orderB orderDB b

theorem Coupled.transC (a : Coupled O ρ θ σ τ) (t : Tangent69 h O η)
    (l : DeepMotion h O η σ)
    (b : Matched O θ (ρ^9) (ZeroBE.c.eval σ) (ZeroBE.c.eval τ)) :
    Matched O θ (ρ^9) ((D6 ZeroBE.c).eval σ) ((D6 ZeroBE.c).eval τ) :=
  a.derivative t l (by decide +kernel : goodAS ZeroBE.c=true)
    (by decide +kernel : goodAS fixC=true) okC okDC orderC orderDC b

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
