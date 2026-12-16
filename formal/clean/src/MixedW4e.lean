import EdgeW4e
import DivideW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {r φ μ ν : K}
variable {M : IntermediateField ℂ K}

noncomputable def Fits (O : ValuationSubring K) (σ : ℕ → K) (φ : K) :=
  ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ ∧
    ((φ=0 ∧ FirstW4a O σ γ ∧ GraphZeroW4a O σ) ∨
     (φ=1 ∧ SecondW4a O σ γ ∧ GraphOneW4a O σ))

theorem oneFace (co : ConstantsIn O) (c : Base139 O σ) (lim : Limits140 O σ)
    (gr : GraphW4a O σ)
    {m n : ResidueField O} (f : Faces O σ m n)
    (rm : Reduces O (μ/(σ 9)^2) m) (rn : Reduces O (ν/(σ 9)^2) n) :
    ∃ φ : K, Fits O σ φ ∧ φ ∈ O ∧
      ∀ s, SpanW4a O σ s → Tiny134 O (σ 9*s) (gapE σ μ ν (coeffL σ φ) (coeffN σ φ)) := by
  obtain ⟨γ,i,k,l,ng,_,_,_,rg,rj,rk,rl,cases⟩ := f
  have h := gr.2.1.toBound140
  rcases cases with ⟨a,b,rfl,rfl⟩|⟨a,b,rfl,rfl⟩
  · exact ⟨0,⟨γ,ng,rg,.inl ⟨rfl,a,b⟩⟩,O.zero_mem,
      fun _ j => cross₀ co c h j lim (jets₀ c j rg a b rj rm rn)⟩
  · exact ⟨1,⟨γ,ng,rg,.inr ⟨rfl,a,b⟩⟩,O.one_mem,
      fun _ j => cross₁ co c h j lim (jets₁ co c j rg a b rk rl rm rn)⟩

noncomputable def diffE (σ : ℕ → K) (r : K) :=
  D r (normalized (pc.eval σ) (σ 9) (σ 10))/Transport4c.base σ - σ 2*σ 11

theorem mixed (c : Base139 O σ) (lim : Limits140 O σ) (gr : GraphW4a O σ)
    (sys : System O M r σ) :
    σ 2 ≠ 0 ∧ σ 10 ≠ 0 ∧ ∃ φ : K, Fits O σ φ ∧
      ∀ s, SpanW4a O σ s → Tiny134 O s
        (diffE σ r - (σ 9*coeffL σ φ + Transport4c.base σ*coeffN σ φ)/σ 10) := by
  obtain ⟨_,_,clock,cen,_,_,_,_,_,_,⟨_,_,f,_,rm,rn,_⟩,_,_,dy,a,w,y,na,nw,ny,ra,_,rd,_⟩ := sys
  obtain ⟨φ,fit,mf,g⟩ := oneFace clock.co c lim gr f rm rn
  obtain ⟨ml,mn⟩ := coeffMem clock.co c mf
  exact ⟨ra.nonzero na,rd.nonzero ny,φ,fit,fun s j =>
    clean (a:=σ 2) (w:=σ 11) c.nz c.ng (c.mem 9) c.gv cen.hp rd ny
      j.mz j.mt ml mn dy (g s j)⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

