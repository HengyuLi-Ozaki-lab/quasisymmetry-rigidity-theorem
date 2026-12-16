import ChoiceBF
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η θ ρ : K} {σ : ℕ → K}

theorem coreFlow (l : Motion h O η σ) :
    η*δ (coreBB σ)=(2-2*coreBB σ+σ 12)*(coreBB σ) := by
  unfold coreBB
  simp only [Derivation.leibniz,smul_eq_mul]
  have e0 : η*δ (σ 0)=0 := by
    rw [l.drive 0 (by decide)]
    change ((0:ℤ):K)=0; exact Int.cast_zero
  have e2 : η*δ (σ 2)=0 := by
    rw [l.drive 2 (by decide)]
    change ((0:ℤ):K)=0; exact Int.cast_zero
  have e13 := l.drive 13 (by decide)
  have e14 := l.drive 14 (by decide)
  rw [velocitySlot13] at e13
  rw [velocitySlot14] at e14
  linear_combination σ 2*σ 14*σ 13*e0+σ 0*σ 14*σ 13*e2+
    σ 2*σ 0*σ 14*e13+σ 2*σ 0*σ 13*e14

theorem velocity15 (l : Motion h O η σ) :
    σ 15-(-8*(coreBB σ)^2+8*(coreBB σ)^3) =
      η*δ (σ 11+2*(coreBB σ)^2)-σ 12*(4*(coreBB σ)^2) := by
  have e := l.drive 11 (by decide)
  rw [velocitySlot11] at e
  simp only [sq,Derivation.leibniz,map_add,smul_eq_mul,Fast.derivative_numeral δ 2]
  linear_combination -e-4*coreBB σ*coreFlow l

theorem Near.gap {x y : K} (i : θ∈O) (a : x∈O) (b : (x-y)/θ∈O) (n : θ≠0) :
    Near O θ x y := by
  have d := O.toSubring.mul_mem b i
  rw [div_mul_cancel₀ _ n] at d
  have m := O.toSubring.sub_mem a d
  rw [sub_sub_cancel] at m
  exact ⟨a,m,b⟩

theorem Error.aim (e : Error O σ ρ θ) (f : CutBB.At O σ ρ)
    (g : Tangent69 h O η) (l : Motion h O η σ)
    (c : Stage O (ρ^2) σ) (j : ℕ) (hj : j<36) :
    Near O θ (σ j/ρ^wt j) (anchorVal false σ j/ρ^wt j) := by
  refine Near.gap e.it (f.val j hj) ?_ e.nt
  have dc : coreBB σ ∈ intrinsic h :=
    mul_mem (mul_mem (mul_mem (l.inside 2 (by decide)) (l.inside 0 (by decide)))
      (l.inside 14 (by decide))) (l.inside 13 (by decide))
  have mc : coreBB σ∈O := O.toSubring.mul_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem (c.mem 2) (c.mem 0)) (c.mem 14)) (c.mem 13)
  have dH : σ 16/ρ^2/θ∈O := by
    have t := e.z
    rw [div_div] at t
    have u := differential_bound g (l.inside 12 (by decide)) t
    rwa [l.drive 12 (by decide),velocitySlot12,←div_div] at u
  have d2H : σ 17/ρ^2/θ∈O := by
    rw [div_div] at dH
    have u := differential_bound g l.ih dH
    rwa [l.dh,←div_div] at u
  have dy : (σ 15-(-8*(coreBB σ)^2+8*(coreBB σ)^3))/ρ^2/θ∈O := by
    have t := e.y
    rw [div_div] at t
    have u := differential_bound g
      (add_mem (l.inside 11 (by decide)) (mul_mem (ofNat_mem _ 2) (pow_mem dc 2))) t
    have s := O.toSubring.mul_mem e.z
      (O.toSubring.mul_mem (ofNat_mem O.toSubring 4) (O.pow_mem mc 2))
    rw [velocity15 l,div_div,sub_div]
    rw [div_div,div_mul_eq_mul_div] at s
    exact O.toSubring.sub_mem u s
  rw [←sub_div]
  unfold anchorVal anchor
  split_ifs <;> subst_vars <;>
    simp only [show wt 10=1 from rfl,coreY,powHW1j_evalBB,atom_evalBB,lit_evalBB,add_evalBB,mul_evalBB,Int.cast_zero,
      Int.cast_ofNat,Int.cast_neg,sub_zero,sub_neg_eq_add,neg_mul,sub_self,zero_div,pow_one] <;>
    first | exact e.a | exact e.x | exact e.z | exact e.y | exact dH | exact d2H | (rw [←neg_mul]; exact dy) |
      exact O.zero_mem | decide

theorem Error.windows (e : Error O σ ρ θ) (nr : ρ≠0) (sr : Reduces O ρ 0)
    (g : Tangent69 h O η) (l : Motion h O η σ) (c : Stage O (ρ^2) σ) :
    Window O σ (anchorVal false σ) 1 ρ θ ∧
    Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ := by
  have f := CutBB.frame_at (squareFrame c nr sr)
  constructor
  · refine ⟨nr,sr,one_ne_zero,O.one_mem,c.frame.sq,c.frame.sq,?_⟩
    intro j hj
    rw [one_pow,one_mul]
    exact e.aim f g l c j hj
  · refine ⟨nr,sr,c.frame.nc,c.frame.ic,c.frame.sq,c.frame.sq,?_⟩
    intro j hj
    by_cases q : j=9
    · subst j
      change Near O θ (σ 9/((σ 9/ρ^2)^1*ρ^2)) (σ 9/((σ 9/ρ^2)^1*ρ^2))
      rw [pow_one,div_mul_cancel₀ _ c.frame.nr,div_self c.nz]
      exact Near.same O.one_mem
    have eq : anchorVal true σ j=anchorVal false σ j := by simp only [anchorVal,anchor,q,if_false]
    rw [eq,point,if_neg q,pow_zero,one_mul]
    exact e.aim f g l c j hj

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
