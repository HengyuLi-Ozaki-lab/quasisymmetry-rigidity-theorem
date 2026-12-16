import SolveAHb
import SolveBHb
import Final0au
import FinalHa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open QSR.Target QSR.LocalJet Third NormalizeHb Series0ax Taylor0av CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}

theorem excludeA (φ : ℝ →+* E) (pr : EndW0r.profile m r) {w h t y z : E}
    (u : Series0ax.Solved (fun i => φ (Taylor0av.consts m r i)) (φ (Bound0y.tag m r)) w h t y z)
    (xi : Bound0y.tag m r = 52/9) (p : CommonTD.H2 m r = -320/27) {e : ℝ} (gf : CommonTP.GF0 m r e) :
    False := by
  have na := (map_ne_zero φ).mpr m.a_ne
  have nb : φ m.b ≠ 0 := (map_ne_zero φ).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have hs : Strong (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (Bound0y.tag m r))
      (φ (r.f₃ 0)) (φ (r.f₃ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 2)) (φ r.n₂) w h t := u.1
  obtain ⟨hr,hp⟩ := transfer φ pr
  have hx := congrArg φ xi
  have ep := congrArg φ p
  simp only [map_div₀,map_ofNat,map_neg] at hx ep
  obtain ⟨em,eu,ex,et⟩ := solveA (scale na nb hs) (ofGF0 φ gf) hr hx (hp.trans ep)
  have nm : aM (φ m.b * φ m.lam) ≠ 0 := by
    rw [← em]
    exact mul_ne_zero na (pow_ne_zero _ nb)
  exact noA _ _ _ _ nm (projectA u.2 em eu ex et)

theorem excludeB (φ : ℝ →+* E) (pr : EndW0r.profile m r) {w h t y z : E}
    (u : Series0ax.Solved (fun i => φ (Taylor0av.consts m r i)) (φ (Bound0y.tag m r)) w h t y z)
    (xi : Bound0y.tag m r = -7796/583) (p : CommonTD.H2 m r = -3842240/339889) {e : ℝ} (gf : CommonTP.GF1 m r e) :
    False := by
  have na := (map_ne_zero φ).mpr m.a_ne
  have nb : φ m.b ≠ 0 := (map_ne_zero φ).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have hs : Strong (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (Bound0y.tag m r))
      (φ (r.f₃ 0)) (φ (r.f₃ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 2)) (φ r.n₂) w h t := u.1
  obtain ⟨hr,hp⟩ := transfer φ pr
  have hx := congrArg φ xi
  have ep := congrArg φ p
  simp only [map_div₀,map_ofNat,map_neg] at hx ep
  obtain ⟨em,eu,ex,et⟩ := solveB (scale na nb hs) (ofGF1 φ gf) hr hx (hp.trans ep)
  have nm : bM (φ m.b * φ m.lam) ≠ 0 := by
    rw [← em]
    exact mul_ne_zero na (pow_ne_zero _ nb)
  exact noB _ _ _ _ nm (projectB u.2 em eu ex et)

end QSR.Integration.Ord.AxisField.Lower.Labels0au
