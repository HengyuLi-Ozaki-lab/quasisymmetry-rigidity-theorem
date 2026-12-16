import ArcBJ
import BandBJ
import WindowBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η θ ρ : K} {σ : ℕ → K}

noncomputable def omegaII (σ : ℕ → K) (θ : K) (j : ℕ) :=
  if active j then (σ j-(anchorII j).eval σ)/θ else σ j

theorem sameAnchor (σ : ℕ → K) (θ : K) (j : ℕ) :
    (anchorII j).eval (omegaII σ θ)=(anchorII j).eval σ := by
  by_cases e : active j=true
  · simp only [anchorII,e,if_true]
    split_ifs <;> rfl
  · have h10 : j≠10 := fun h => e (by subst j;decide)
    have h11 : j≠11 := fun h => e (by subst j;decide)
    have h15 : j≠15 := fun h => e (by subst j;decide)
    simp only [anchorII,h10,h11,h15,e,Bool.false_eq_true,if_false,atom_evalHW1j,omegaII]

theorem move (σ : ℕ → K) (θ x : K) (j : ℕ) :
    curve (omegaII σ θ) x j=(anchorII j).eval σ+x*((σ j-(anchorII j).eval σ)/θ) := by
  rw [curve,sameAnchor,variation]
  by_cases e : active j=true
  · simp only [e,if_true,atom_evalHW1j,omegaII]
  have h10 : j≠10 := fun h => e (by subst j;decide)
  have h11 : j≠11 := fun h => e (by subst j;decide)
  have h15 : j≠15 := fun h => e (by subst j;decide)
  simp only [anchorII,h10,h11,h15,e,Bool.false_eq_true,if_false,atom_evalHW1j,lit_evalHW1j,sub_self,zero_div,Int.cast_zero]

theorem Band.vel (v : Band O σ ρ θ) (g : Tangent69 h O η) (l : Motion h O η σ) :
    (σ 15-(-4*ρ^2+2*ρ^3))/ρ^2/θ∈O := by
  have c := v.y
  rw [div_div] at c
  have r : ρ∈intrinsic h := by rw [←v.base]; exact l.inside 10 (by decide)
  have w := differential_bound g (add_mem (l.inside 11 (by decide)) (pow_mem r 2)) c
  have t := l.drive 10 (by decide)
  rw [velocitySlot10,v.base] at t
  have k : η*δ (σ 11+ρ^2)=σ 15-(-4*ρ^2+2*ρ^3)+2*ρ*(σ 11+ρ^2) := by
    have h := l.drive 11 (by decide)
    rw [velocitySlot11] at h
    simp only [sq,Derivation.leibniz,map_add,smul_eq_mul]
    linear_combination h+2*ρ*t
  rw [k,add_div] at w
  have z := O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem O.toSubring 2) (as_member v.sr)) c
  rw [←mul_div_assoc] at z
  have i := O.toSubring.sub_mem w z
  rwa [add_sub_cancel_right,←div_div] at i

theorem Band.dev (e : Band O σ ρ θ)
    (g : Tangent69 h O η) (l : Motion h O η σ) (j : ℕ) :
    (σ j-(anchorII j).eval σ)/ρ^wt j/θ∈O := by
  have dh : σ 16/ρ^2/θ∈O := by
    have t := e.z
    rw [div_div] at t
    have u := differential_bound g (l.inside 12 (by decide)) t
    rwa [l.drive 12 (by decide),velocitySlot12,←div_div] at u
  have ddh : σ 17/ρ^2/θ∈O := by
    rw [div_div] at dh
    have u := differential_bound g l.ih dh
    rwa [l.dh,←div_div] at u
  let R := 2*coreBB σ
  have er : rII.eval σ=R := by delta rII; rw [mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat]; rfl
  have u : (ρ-R)/ρ/θ∈O := by
    rw [←neg_sub,neg_div,neg_div]
    exact O.toSubring.neg_mem e.u
  have n : Near O θ (ρ/ρ) (R/ρ) := Near.gap (as_member e.st)
    (by rw [div_self e.nr];exact O.one_mem) (by rwa [←sub_div]) e.nt
  have m2 := (n.pow 2).diff
  have m3 := (n.pow 3).diff
  rw [div_pow,div_pow,←sub_div] at m2 m3
  have n2 := O.toSubring.sub_mem e.y m2
  rw [←sub_div,←sub_div,show σ 11+ρ^2-(ρ^2-R^2)=σ 11+R^2 by ring] at n2
  have n3 := O.toSubring.mul_mem (ofNat_mem O.toSubring 2)
    (O.toSubring.mul_mem m3 (as_member e.sr))
  have n4 := O.toSubring.mul_mem (ofNat_mem O.toSubring 4) m2
  rw [div_right_comm _ _ θ,show ρ^3=ρ^2*ρ by ring,←div_div,div_mul_cancel₀ _ e.nr,
    ←mul_div_assoc,←mul_div_assoc,div_right_comm] at n3
  rw [←mul_div_assoc,←mul_div_assoc] at n4
  have s := O.toSubring.add_mem (O.toSubring.sub_mem (e.vel g l) n4) n3
  rw [←sub_div,←sub_div,←add_div,←add_div] at s
  rw [show σ 15-(-4*ρ^2+2*ρ^3)-4*(ρ^2-R^2)+2*(ρ^2*ρ-R^3)=σ 15-(-4*R^2+2*R^3) by ring] at s
  by_cases a : j=10
  · subst j;change (σ 10-rII.eval σ)/ρ^1/θ∈O; rwa [er,e.base,pow_one]
  by_cases b : j=11
  · subst j
    simp only [anchorII,show ¬11=10 by decide,if_false,if_true,lit_evalHW1j,mul_evalHW1j,
      Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,powHW1j_eval,er]
    exact n2
  by_cases c : j=15
  · subst j
    simp only [anchorII,show ¬15=10 by decide,show ¬15=11 by decide,if_false,if_true,
      add_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_neg,Int.cast_ofNat,powHW1j_eval,er]
    exact s
  simp only [anchorII,a,b,c,if_false]
  split
  · next hj =>
    rw [lit_evalHW1j,Int.cast_zero,sub_zero]
    simp only [active,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | exact e.a | exact e.z | exact dh | exact ddh
  · rw [atom_evalHW1j,sub_self,zero_div,zero_div]; exact O.zero_mem

theorem Band.arc (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ)
    (g : Tangent69 h O η) (l : Motion h O η σ) : Arc O σ ρ θ := by
  refine ⟨e.nt,e.st,c.nz,omegaII σ θ,c.frame.sq,?_,?_⟩
  · funext j
    rw [move,mul_div_cancel₀ _ e.nt,add_sub_cancel]
  intro x ix
  have v := CutBB.frame_at (squareFrame c e.nr e.sr)
  refine ⟨e.nr,e.sr,?_,?_⟩
  · change (σ 0+x*((0:ℤ):K))^2= -1
    rw [Int.cast_zero,mul_zero,add_zero,v.sq]
  intro j hj
  have d := e.dev g l j
  have r := O.toSubring.mul_mem d (as_member e.st)
  rw [div_mul_cancel₀ _ e.nt,sub_div] at r
  have y := O.toSubring.sub_mem (v.val j hj) r
  rw [sub_sub_cancel] at y
  rw [move,add_div,mul_div_assoc,div_right_comm _ θ]
  exact O.toSubring.add_mem y (O.toSubring.mul_mem ix d)

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
