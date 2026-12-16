import CoreBJ
import WitnessBJ
import RankBJ
import InitialBM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {O : ValuationSubring K} {ω σ : ℕ → K} {ρ θ : K}
variable {w : ResidueField O}

theorem Core.endgame (a : Core O ω) (co : ConstantsIn O)
    (m : ∀ j, ω j∈O) (sq : ω 0^2= -1)
    (nr : ω 13≠0) (sr : Reduces O (ω 13) 0) (nt : ω 18≠0) (st : Reduces O (ω 18) 0)
    (ri : ∃ r, Reduces O (ω 0) r ∧ r≠0)
    (ra : ∃ r, Reduces O (ω 2) r ∧ r≠0)
    (rt : ∃ r, Reduces O (ω 14) r ∧ r≠0)
    (rw₀ : Reduces O (ω 1) w) (nw : w≠0)
    (ne : Reduces O (ω 9) 0 → Reduces O (ω 10) 0 → Reduces O (ω 11) 0 → Reduces O (ω 12) 0 → False) :
    False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let ν : ℕ → ResidueField O := fun j => residue O (⟨ω j,m j⟩:O)
  have read : ∀ j, Reduces O (ω j) (ν j) := fun j => Reduces.self (⟨ω j,m j⟩ : O)
  have nz {j : ℕ} (h : ∃ r, Reduces O (ω j) r ∧ r≠0) : ν j≠0 := by
    obtain ⟨_,q,n⟩ := h
    rwa [(read j).unique q]
  have ni := nz ri
  have na := nz ra
  have nd := nz rt
  have sq' : ν 0^2= -1 := by
    have s := (read 0).pow 2
    rw [sq] at s
    exact s.unique (Reduces.one O).neg
  have h₁ := (read 13).unique sr
  have h₂ := (read 18).unique st
  have zero (p : Form65) (d : Tiny134 O (ω 13^2) (p.eval ω)) : p.eval ν=0 := by
    have z := smulW1f d (O.pow_mem (as_member sr) 2)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ nr)] at z
    exact (substitute co read p).unique z
  obtain ⟨x,y,z⟩ := initialBJ sq' ni na nd h₁ h₂
    (zero _ a.g) (zero _ a.b) (zero _ a.c) (zero _ a.f)
  have nV : ν 9≠0 := by
    intro v
    simp only [v,zero_mul,mul_zero] at x y z
    apply ne
    · exact v ▸ read 9
    · exact x ▸ read 10
    · exact y ▸ read 11
    · exact z ▸ read 12
  obtain ⟨ψ,u₁,u₂,u₃,u₄,s⟩ := CornerBJ.choose co read h₁ h₂ nr x y z
  obtain ⟨g,b,c,f⟩ := atPace m sq nr sr nt st
  have mW : ν 1≠0 := by rwa [(read 1).unique rw₀]
  have sol := CornerBJ.rank (v:=tag ν u₁ u₂ u₃ u₄) sq' ni mW na nd nV
    (s.row0 co nr a.g g) (s.row0 co nr a.b b) (s.row0 co nr a.c c) (s.row0 co nr a.f f)
  obtain ⟨d₁,d₂,d₃,d₄⟩ := sol
  rcases s.witness with e|e|e|e
  · exact one_ne_zero (e.symm.trans d₁)
  · exact one_ne_zero (e.symm.trans d₂)
  · exact one_ne_zero (e.symm.trans d₃)
  · exact one_ne_zero (e.symm.trans d₄)

theorem Band.none (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ)
    (a : Short O σ ρ θ) (rw₀ : Reduces O (σ 1) w) (nw : w≠0) : False :=
  (a.core e c).endgame c.co (e.bounded c) c.frame.sq e.nr13 c.u e.nt e.st
    c.i c.a c.t rw₀ nw e.nontrivial

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
