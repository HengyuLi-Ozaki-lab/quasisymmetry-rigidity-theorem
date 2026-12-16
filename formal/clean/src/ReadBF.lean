import RelativeBF
import RankBF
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

variable {O : ValuationSubring K} {σ : ℕ → K} {ρ θ : K}
variable {X U Z A : ResidueField O}

theorem small (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (w : Window O σ (anchorVal false σ) 1 ρ θ)
    {j : ℕ} {f p : Form65}
    (h : Tiny134 O (θ*ρ^8) (f.eval σ)) (d : j≤8)
    (zero : exactBF (mapForm (anchor false) f)=true)
    (test : check dblBB 9 0 j (subHW1j f p)=true) :
    Tiny134 O (θ*ρ^j) (p.eval σ-p.eval (anchorVal false σ)) := by
  have a := w.graded test
  have u := exact_eval c.frame.sq zero
  rw [evalMap] at u
  change f.eval (anchorVal false σ)=0 at u
  rw [pow_zero,one_mul,subHW1j_eval,subHW1j_eval,u] at a
  have s := (toSmall e.nt w.nr w.sr d h).sub a
  convert s using 1
  ring

theorem read (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (w : Window O σ (anchorVal false σ) 1 ρ θ)
    (rx : Reduces O (σ 10/ρ) X) (ry : Reduces O (coreBB σ/ρ) X)
    (rz : Reduces O (σ 12/ρ^2) 0) (ra : Reduces O ((σ 9*σ 14)/ρ^2) 0)
    (du : Reduces O ((σ 10-coreBB σ)/ρ/θ) U)
    (dz : Reduces O (σ 12/ρ^2/θ) Z)
    (da : Reduces O ((σ 9*σ 14)/ρ^2/θ) A)
    {j : ℕ} {f p : Form65}
    (h : Tiny134 O (θ*ρ^8) (f.eval σ)) (d : j≤8)
    (hp : pureBB p=true ∧ massBB p=j)
    (zero : exactBF (mapForm (anchor false) f)=true)
    (test : check dblBB 9 0 j (subHW1j f (mapForm pullBB p))=true) :
    (tangent p).eval (varsBB X U Z A)=0 := by
  have q := small c e w h d zero test
  have ex : anchorVal false σ 10=coreBB σ := rfl
  have ey : coreBB (anchorVal false σ)=coreBB σ := rfl
  have ez : anchorVal false σ 12=0 := Int.cast_zero
  have ea : anchorVal false σ 9=0 := Int.cast_zero
  unfold Tiny134 at q
  rw [evalMap,evalMap,pullBB_eval,pullBB_eval,ex,ey,ez,ea,zero_mul,←hp.2,
    mul_comm θ,←div_div,sub_div,homogeneousBB _ _ _ _ _ p hp.1,
    homogeneousBB _ _ _ _ _ p hp.1,zero_div] at q
  rw [sub_div] at du
  exact (slope c.co _ (lens rx ry rz ra du dz da) p).2.2.unique q

theorem forceZero (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (w : Window O σ (anchorVal false σ) 1 ρ θ)
    (rx : Reduces O (σ 10/ρ) X) (ry : Reduces O (coreBB σ/ρ) X) (nx : X≠0)
    (rz : Reduces O (σ 12/ρ^2) 0) (ra : Reduces O ((σ 9*σ 14)/ρ^2) 0)
    (b : Tiny134 O (θ*ρ^8) (octB.eval σ))
    (t : Tiny134 O (θ*ρ^8) (octC.eval σ))
    (f : Tiny134 O (θ*ρ^8) (octF.eval σ)) :
    Reduces O ((σ 10-coreBB σ)/ρ/θ) 0 ∧
    Reduces O (σ 12/ρ^2/θ) 0 ∧
    Reduces O (σ 9/ρ^2/θ) 0 := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have du := Reduces.self (⟨_,e.x⟩ : O)
  have dz := Reduces.self (⟨_,e.z⟩ : O)
  have dp := Reduces.self (⟨_,e.a⟩ : O)
  obtain ⟨t₀,rt,nt⟩ := c.t
  have da := dp.mul rt
  change Reduces O (σ 9/ρ^2/θ*σ 14) _ at da
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at da
  have v := rank nx
    (read (j:=4) c e w rx ry rz ra du dz da b (by decide) gradeBBB baseB readBBB)
    (read (j:=6) c e w rx ry rz ra du dz da t (by decide) gradeCBB baseC readCBB)
    (read (j:=7) c e w rx ry rz ra du dz da f (by decide) gradeFBB baseF readFBB)
  obtain ⟨su,sz,sa⟩ := v
  rw [su] at du
  rw [sz] at dz
  rw [(mul_eq_zero.mp sa).resolve_right nt] at dp
  exact ⟨du,dz,dp⟩

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
