import PullBF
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
open OriginAG
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R ρ θ : K}
variable {σ : ℕ → K}


theorem solveM (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ) :
    Tiny134 O ((θ*ρ^8)) (gap8M.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have p := pullP c b w e
  rw [sum8P,mul_evalHW1j] at p
  exact p.cancel (pivot8MP c) (by norm_num)

theorem solveQ (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ)
    (md : Tiny134 O ((θ*ρ^8)) (gap8D.eval σ)) (mm : Tiny134 O ((θ*ρ^8)) (gap8M.eval σ)) :
    Tiny134 O ((θ*ρ^8)) (gap8Q.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  exact triangular8 (a:=octHD) (b:=gap8D) (f:=octHM) (d:=gap8M)
    (j:=octHQ) (k:=gap8Q) (pullH c b w e) (member131 c.mem octHD) md
      (member131 c.mem octHM) mm (pivot8HQ c) (by norm_num)

theorem solveY (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ)
    (md : Tiny134 O ((θ*ρ^8)) (gap8D.eval σ)) (mm : Tiny134 O ((θ*ρ^8)) (gap8M.eval σ))
    (mq : Tiny134 O ((θ*ρ^8)) (gap8Q.eval σ)) :
    Tiny134 O ((θ*ρ^8)) (gap8Y.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  exact triangular8last (a:=octGD) (b:=gap8D) (f:=octGM) (d:=gap8M)
    (j:=octGQ) (k:=gap8Q) (l:=octGY) (m:=gap8Y) (pullG c b w e) (member131 c.mem octGD) md
      (member131 c.mem octGM) mm (member131 c.mem octGQ) mq (pivot8GY c) (by norm_num)

theorem solve (c : Stage O (ρ^2) σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ) :
    Tiny134 O ((θ*ρ^8)) (gap8M.eval σ) ∧ Tiny134 O ((θ*ρ^8)) (gap8Y.eval σ) ∧
      Tiny134 O ((θ*ρ^8)) (gap8Q.eval σ) := by
  have cm := solveM c b w e
  have cd := dm8 l g cm
  have cq := solveQ c b w e cd cm
  exact ⟨cm,solveY c b w e cd cm cq,cq⟩

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
