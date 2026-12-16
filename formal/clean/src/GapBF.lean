import ReadBF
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
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ θ : K}

noncomputable def shortY : Form65 :=
  .mul (.lit 3888)
    (.add (.add (.atom 11) (.mul (.mul (.lit 2) (.atom 10)) coreY)) (.mul (.lit 6) (.atom 12)))

theorem lowY : check dblBB 9 0 2 (subHW1j gap8Y shortY)=true := by decide +kernel
theorem baseY : exactBF (mapForm (anchor false) gap8Y)=true := by decide +kernel
theorem evalY (σ : ℕ → K) :
    shortY.eval σ=3888*(σ 11+2*σ 10*coreBB σ+6*σ 12) := by
  simp only [shortY,coreY,coreBB,lit_evalBB,atom_evalBB,mul_evalBB,add_evalBB,Int.cast_ofNat]

theorem zeroY (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (w : Window O σ (anchorVal false σ) 1 ρ θ)
    (cy : Tiny134 O (θ*ρ^8) (gap8Y.eval σ)) (iy : coreBB σ/ρ∈O)
    (dx : Reduces O ((σ 10-coreBB σ)/ρ/θ) 0) (dz : Reduces O (σ 12/ρ^2/θ) 0) :
    Reduces O ((σ 11+2*(coreBB σ)^2)/ρ^2/θ) 0 := by
  have z := small (j:=2) c e w cy (by decide) baseY lowY
  have eq : shortY.eval (anchorVal false σ)=0 := by
    rw [evalY]
    have ex : anchorVal false σ 10=coreBB σ := rfl
    have ey : coreBB (anchorVal false σ)=coreBB σ := rfl
    have ez : anchorVal false σ 12=0 := Int.cast_zero
    have ev : anchorVal false σ 11= -2*(coreBB σ)^2 := by
      change (((-2:ℤ):K)*(powHW1j coreY 2).eval σ)=_
      rw [Int.cast_neg,Int.cast_ofNat,powHW1j_evalBB]
      rfl
    rw [ex,ey,ez,ev]
    ring
  rw [eq,sub_zero,evalY] at z
  have u := cancelNat c.co 3888 (x:=σ 11+2*σ 10*coreBB σ+6*σ 12) (η:=θ*ρ^2)
    (by simpa only [Nat.cast_ofNat] using z)
  have d := smulW1f dx (O.toSubring.mul_mem (ofNat_mem O.toSubring 2) iy)
  have r := smulW1f dz (ofNat_mem O.toSubring 6)
  unfold Tiny134 at u
  convert (u.sub d).sub r using 1 <;> ring

theorem none {X : ResidueField O} (c : Stage O (ρ^2) σ) (e : Error O σ ρ θ)
    (w : Window O σ (anchorVal false σ) 1 ρ θ)
    (rx : Reduces O (σ 10/ρ) X) (ry : Reduces O (coreBB σ/ρ) X) (nx : X≠0)
    (rz : Reduces O (σ 12/ρ^2) 0) (ra : Reduces O ((σ 9*σ 14)/ρ^2) 0)
    (cy : Tiny134 O (θ*ρ^8) (gap8Y.eval σ))
    (cb : Tiny134 O (θ*ρ^8) (octB.eval σ))
    (cc : Tiny134 O (θ*ρ^8) (octC.eval σ))
    (cf : Tiny134 O (θ*ρ^8) (octF.eval σ)) : False := by
  obtain ⟨dx,dz,da⟩ := forceZero c e w rx ry nx rz ra cb cc cf
  have dy := zeroY c e w cy (as_member ry) dx dz
  have impossible (y : K) (r : Reduces O (y/θ) 0) (eq : θ=y) : False := by
    rw [←eq,div_self e.nt] at r
    exact one_ne_zero ((Reduces.one O).unique r)
  rcases e.max with a|a|a|a
  · exact impossible _ da a
  · exact impossible _ dz a
  · exact impossible _ dx a
  · exact impossible _ dy a

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
