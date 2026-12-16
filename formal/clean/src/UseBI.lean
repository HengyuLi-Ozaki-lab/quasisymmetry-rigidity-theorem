import OuterBI
import OctBBB
import OctCBB
import OctGBB
import AnchorGBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open CutBB
variable {O : ValuationSubring K} {θ ρ C x y u v : K} {σ τ : ℕ → K}
variable {n j i a b : ℕ} {p q : Raw}

theorem compareB (f : Window O σ τ C ρ θ) :
    Tiny134 O (θ*ρ^8) (res8B.eval σ-res8B.eval τ) := f.soundTape check8B

theorem compareC (f : Window O σ τ C ρ θ) :
    Tiny134 O (θ*ρ^8) (res8C.eval σ-res8C.eval τ) := f.soundTape check8C

theorem Window.leadNear (f : Window O σ τ C ρ θ) :
    Near O θ (leadG.eval σ/(C*ρ^2)) (leadG.eval τ/(C*ρ^2)) := by
  have s := f.val 9 (by decide)
  have i := f.norm 0 (by decide)
  have a := f.norm 2 (by decide)
  have t := f.norm 14 (by decide)
  change Near O θ (σ 9/(C^1*ρ^2)) (τ 9/(C^1*ρ^2)) at s
  rw [pow_one] at s
  norm_num [wt] at i a t
  have e : Near O θ (2:K) 2 := Near.same (ofNat_mem _ _)
  have g : Near O θ (8:K) 8 := Near.same (ofNat_mem _ _)
  have z := e.mul ((g.mul (i.pow 2)).mul ((a.pow 4).mul (s.mul (t.pow 2))))
  simp only [leadG,factorG,mul_evalHW1j,lit_evalHW1j,powHW1j_eval,atom_evalHW1j,Int.cast_ofNat]
  convert z using 1 <;> ring

theorem unpacking {z : K} (P F M : Form65)
    (h : Tiny134 O z ((P.eval σ-(Form65.mul (.lit 2) F).eval σ*M.eval σ)-
      (P.eval τ-(Form65.mul (.lit 2) F).eval τ*M.eval τ))) :
    Tiny134 O z ((subHW1j P (.mul (.lit 2) (.mul F M))).eval σ-
      (subHW1j P (.mul (.lit 2) (.mul F M))).eval τ) := by
  simp only [subHW1j_eval,mul_evalHW1j,mul_assoc] at h ⊢
  exact h

theorem Window.compareGlocal (f : Window O σ τ C ρ θ) :
    Tiny134 O (θ*(C*ρ^10)) (res8Glocal.eval σ-res8Glocal.eval τ) :=
  unpacking bigG factorG combo8G (f.pullPower check8G f.leadNear rfl)

theorem compareG (a : Stage O (ρ^2) σ) (f : Window O σ τ (σ 9/ρ^2) ρ θ) (eq : τ 9=σ 9) :
    Tiny134 O (θ*((σ 9/ρ^2)*ρ^10)) (res8Glocal.eval σ-res8Glocal.eval τ) :=
  f.compareGlocal

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
