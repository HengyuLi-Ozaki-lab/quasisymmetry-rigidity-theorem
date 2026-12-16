import ReadTI
import FlightTI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTI
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}

open FastGe
variable {i : ℂ} {p : Panel h O (eps h i) d}
    {χ A B C : ResidueField O}

theorem Flight.transfer (z : Flight p i χ A B C) (r : Remaining) (j : ℕ) :
    Tracks p (symbols p r χ (putConstant p.co i) A B C) (inputs h r i j) (feed j) := by
  let σ := symbols p r χ (putConstant p.co i) A B C
  have n : basis σ≠0 := symbols_ne p r χ (putConstant p.co i) A B C
  have zero : Tracks p σ 0 (.lit 0) := by
    simpa only [Nat.cast_zero] using Tracks.natural p σ 0
  have param (k : ℕ) (l : 2≤k) (u : k≤16) :
      Tracks p σ (inputs h r i k) (feed k) := by
    have v : σ k=putConstant p.co (coeff m r k) := by
      unfold σ symbols
      rw [if_neg (by omega), if_pos u]
    have eq : inputs h r i k=turn (coeff m r k) := by
      interval_cases k <;> rfl
    rw [eq]
    unfold feed
    rw [if_neg (by omega),if_pos u]
    apply Tracks.terms n
    change Jet p _ (σ k) (↑(0:ℕ))
    rw [Nat.cast_zero,v]
    exact p.const _
  obtain ⟨x0,x1,x2,x3⟩ := z.xSequence
  obtain ⟨v1,v2,v3⟩ := z.vSequence
  by_cases l : 2≤j ∧ j≤16
  · exact param j l.1 l.2
  have c0 : Jet p (realInclusion m.lam/2) (putConstant p.co (m.lam:ℂ)/2) 0 := by
    simpa only [turn,realInclusion,map_div₀,map_ofNat] using p.const ((m.lam:ℂ)/2)
  by_cases q : j≤30
  · interval_cases j <;> first | exact zero | omega | skip
    · apply Tracks.terms n (.div (.neg (.lit 1)) (.lit 2)) (.atom 32)
      change Jet p _ ((-((1:ℕ):ResidueField O)) / ((2:ℕ):ResidueField O)) A
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using x0
    · apply Tracks.terms n (.div (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32))
      change Jet p _ (((1:ℕ):ResidueField O) / ((2:ℕ):ResidueField O)) ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using x1
    · apply Tracks.terms n (.neg (.lit 1)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32)))
      change Jet p _ (-((1:ℕ):ResidueField O)) ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using x2
    · apply Tracks.terms n (.lit 3) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32))))
      change Jet p _ ((3:ℕ):ResidueField O) ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A)))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using x3
    · apply Tracks.terms n (.div (.mul (.mul (.neg (.lit 5)) (.atom 29)) (.atom 27)) (.lit 48)) (.atom 34)
      change Jet p _ ((((-((5:ℕ):ResidueField O)) * (putConstant p.co i)) * χ) / ((48:ℕ):ResidueField O)) C
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using z.uv
    · apply Tracks.terms n (.lit 0) (.sub (.atom 34) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3)))
      change Jet p _ ((0:ℕ):ResidueField O) (C - (((putConstant p.co i) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using v1
    · apply Tracks.terms n (.lit 0) (.mul (.lit 2) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3)))
      change Jet p _ ((0:ℕ):ResidueField O) (((2:ℕ):ResidueField O) * (((putConstant p.co i) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using v2
    · apply Tracks.terms n (.lit 0) (.mul (.neg (.lit 8)) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3)))
      change Jet p _ ((0:ℕ):ResidueField O) ((-((8:ℕ):ResidueField O)) * (((putConstant p.co i) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using v3
    · apply Tracks.terms n (.lit 0) (.lit 1)
      change Jet p _ ((0:ℕ):ResidueField O) ((1:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using z.ro
    · apply Tracks.terms n (.atom 27) (.atom 33)
      change Jet p _ χ B
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using z.uu
    · apply Tracks.terms n (.lit 0) (.atom 31)
      change Jet p _ ((0:ℕ):ResidueField O) d
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using z.inv
    · apply Tracks.terms n (.atom 29) (.lit 0)
      change Jet p _ (putConstant p.co i) ((0:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using p.const i
    · apply Tracks.terms n (.div (.atom 4) (.lit 2)) (.lit 0)
      change Jet p _ ((putConstant p.co ((m.lam):ℂ)) / ((2:ℕ):ResidueField O)) ((0:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] using c0
  have v : feed j=.lit 0 := by unfold feed;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have u : inputs h r i j=0 := by unfold inputs;dsimp only;rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [v,u]
  exact zero


end CommonTI
end QSR.Integration.Ord.AxisField.Lower
