import SolveBF
import StepsBB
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


theorem relativeB (c : Stage O (ρ^2) σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (v : Window O σ (anchorVal false σ) 1 ρ θ) (cm : Tiny134 O ((θ*ρ^8)) (gap8M.eval σ)) (cy : Tiny134 O ((θ*ρ^8)) (gap8Y.eval σ))
    (cq : Tiny134 O ((θ*ρ^8)) (gap8Q.eval σ)) : Tiny134 O ((θ*ρ^8)) (octB.eval σ) := by
  refine cutGiven (σ:=σ) (z:=θ*ρ^8) (m:=gap8M) (y:=gap8Y) (out:=octB) (f:=octBM) (k:=octBY) (p:=(subHW1j (D6 octySol) (.mul (.lit (1944)) octqSol)))
    c.co c.mem 648 (by decide) cm cy ?_ (backZero c anchorB (compareB v))
  have yy := dy8 l g cy
  delta gap8Q at cq
  rw [subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at cq
  have cl := (cq.mul (show (1944:K)∈O from natCast_mem O.toSubring 1944)).sub yy
  rw [mul_sub,←mul_assoc,show (1944:K)*2=3888 by norm_num,sub_sub_sub_cancel_left] at cl
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat]
  exact cl

theorem relativeC (c : Stage O (ρ^2) σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (v : Window O σ (anchorVal false σ) 1 ρ θ) (cm : Tiny134 O ((θ*ρ^8)) (gap8M.eval σ)) (cy : Tiny134 O ((θ*ρ^8)) (gap8Y.eval σ))
    (cb : Tiny134 O ((θ*ρ^8)) (octB.eval σ)) : Tiny134 O ((θ*ρ^8)) (octC.eval σ) := by
  refine cutGiven (σ:=σ) (z:=θ*ρ^8) (m:=gap8M) (y:=gap8Y) (out:=octC) (f:=octCM) (k:=octCY) (p:=(.add (D6 octB)
    (.mul combC octB)))
    c.co c.mem 324 (by decide) cm cy ?_ (backZero c anchorC (compareC v))
  rw [add_evalHW1j,mul_evalHW1j]
  exact (derivativeBB (p:=octB) l g (by decide +kernel) cb).add (cb.mul (member131 c.mem combC))

theorem relativeF (c : Stage O (ρ^2) σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (v : Window O σ (anchorVal false σ) 1 ρ θ) (cm : Tiny134 O ((θ*ρ^8)) (gap8M.eval σ)) (cy : Tiny134 O ((θ*ρ^8)) (gap8Y.eval σ))
    (cb : Tiny134 O ((θ*ρ^8)) (octB.eval σ)) (cc : Tiny134 O ((θ*ρ^8)) (octC.eval σ)) : Tiny134 O ((θ*ρ^8)) (octF.eval σ) := by
  have df := v.compare test8F
  rw [pow_zero,one_mul] at df
  refine cutGiven (σ:=σ) (z:=θ*ρ^8) (m:=gap8M) (y:=gap8Y) (out:=octF) (f:=octFM) (k:=octFY) (p:=(.add (subHW1j (D6 octC) (.mul (.lit (12)) octC))
    (.mul octCF octB)))
    c.co c.mem 54 (by decide) cm cy ?_ (backZero c anchorF df)
  rw [add_evalHW1j,mul_evalHW1j]
  exact (shiftBB (p:=octC) l g (by decide +kernel) cc 12).add (cb.mul (member131 c.mem octCF))


theorem project (c : Stage O (ρ^2) σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ)
    (v : Window O σ (anchorVal false σ) 1 ρ θ) :
    Tiny134 O (θ*ρ^8) (gap8Y.eval σ) ∧ Tiny134 O (θ*ρ^8) (octB.eval σ) ∧
    Tiny134 O (θ*ρ^8) (octC.eval σ) ∧ Tiny134 O (θ*ρ^8) (octF.eval σ) := by
  obtain ⟨cm,cy,cq⟩ := solve c l g b w e
  have cb := relativeB c l g v cm cy cq
  have cc := relativeC c l g v cm cy cb
  exact ⟨cy,cb,cc,relativeF c l g v cm cy cb cc⟩

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
