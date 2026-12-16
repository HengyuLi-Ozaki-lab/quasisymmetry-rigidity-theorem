import Witness196
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUc
open CommonTT SlowUa
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
variable {F : Type} [_root_.Field F] [CharZero F]

theorem map0 {l : ℕ→ℝ} {H J : ℝ}
    (g : Labels l X0 H L0 (D0 H J) (M0 J) (N0 H J)) (φ : ℝ →+* F) :
    Labels (fun i => φ (l i)) X0 (φ H) L0 (D0 (φ H) (φ J)) (M0 (φ J)) (N0 (φ H) (φ J)) := by
  simpa only [X0,L0,D0,M0,N0,map_sub,map_neg,map_add,map_mul,map_div₀,map_ofNat,map_pow] using g.map φ

theorem map1 {l : ℕ→ℝ} {H J : ℝ}
    (g : Labels l X1 H L1 (D1 H J) (M1 J) (N1 H J)) (φ : ℝ →+* F) :
    Labels (fun i => φ (l i)) X1 (φ H) L1 (D1 (φ H) (φ J)) (M1 (φ J)) (N1 (φ H) (φ J)) := by
  simpa only [X1,L1,D1,M1,N1,map_sub,map_neg,map_add,map_mul,map_div₀,map_ofNat,map_pow] using g.map φ

end QSR.Integration.Ord.AxisField.Lower.SlowUc
