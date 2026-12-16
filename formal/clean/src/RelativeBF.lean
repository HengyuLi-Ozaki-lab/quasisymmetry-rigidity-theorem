import WindowBF
import AnchorPBF
import AnchorHBF
import AnchorGBF
import AnchorBBF
import AnchorCBF
import AnchorFBF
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

variable {O : ValuationSubring K} {σ : ℕ → K} {ρ θ E η : K}

theorem toSmall {d : ℕ} {x : K} (nt : θ≠0) (nr : ρ≠0) (sr : Reduces O ρ 0)
    (h : d≤8) (r : Tiny134 O (θ*ρ^8) x) : Tiny134 O (θ*ρ^d) x := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  rw [hj,pow_add,←mul_assoc,mul_comm] at r
  exact r.drop (O.pow_mem (as_member sr) j) (pow_ne_zero _ nr)

theorem physicalErr (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (nr : ρ≠0) (t : E/ρ∈O) (s : Reduces O E 0) (link : σ 9*E=η) :
    Tiny134 O (σ 9*(θ*ρ^8)) (η^4) := by
  have k := s.pow 2
  rw [zero_pow (by decide : 2≠0)] at k
  have w := smulW1f k (O.toSubring.mul_mem e.a
    (O.toSubring.mul_mem (O.pow_mem c.frame.ic 2) (O.pow_mem t 2)))
  rw [←link]
  unfold Tiny134
  convert w using 1
  field_simp [c.nz,e.nt,nr]
  <;> ring

theorem back {p : Form65} (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (nr : ρ≠0) (test : check wt 9 2 5 (mapForm (anchor true) p)=true)
    (delta : Tiny134 O (θ*((σ 9/ρ^2)*ρ^10)) (p.eval σ-p.eval (anchorVal true σ))) :
    Tiny134 O (σ 9*(θ*ρ^8)) (p.eval σ) := by
  have a := c.frame.sound test
  rw [evalMap] at a
  have v : ((σ 9/ρ^2)^2*(ρ^2)^5)/(σ 9*(θ*ρ^8))∈O := by
    rw [show ((σ 9/ρ^2)^2*(ρ^2)^5)/(σ 9*(θ*ρ^8))=σ 9/ρ^2/θ by
      field_simp [c.nz,e.nt,nr];ring]
    exact e.a
  have u := smulW1f a v
  rw [div_mul_div_cancel₀ (mul_ne_zero (pow_ne_zero _ c.frame.nc) (pow_ne_zero _ c.frame.nr))] at u
  rw [show θ*((σ 9/ρ^2)*ρ^10)=σ 9*(θ*ρ^8) by field_simp [nr];ring] at delta
  change Tiny134 O _ (p.eval (anchorVal true σ)) at u
  have z := delta.add u
  rwa [sub_add_cancel] at z

theorem backZero {p : Form65} (c : Stage O (ρ^2) σ)
    (test : exactBF (mapForm (anchor false) p)=true)
    (delta : Tiny134 O (θ*ρ^8) (p.eval σ-p.eval (anchorVal false σ))) :
    Tiny134 O (θ*ρ^8) (p.eval σ) := by
  have a := exact_eval c.frame.sq test
  rw [evalMap] at a
  change p.eval (anchorVal false σ)=0 at a
  rwa [a,sub_zero] at delta

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
