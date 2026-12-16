import PlaneBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {s : ℂ} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}


noncomputable def TangentCone (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  ∀ {ρ : K} {x y z a : ResidueField O}, ρ≠0 → Reduces O ρ 0 →
    Reduces O (originX h/ρ) x → Reduces O (originE h s/ρ) y →
    Reduces O (shift h s/ρ^2) z → Reduces O (originA h s/ρ^2) a →
    ∀ co : ConstantsIn O, z=8*(a/putConstant co s) ∧
      ((a=0 ∧ x*(8*x-y)*(4*x-y)=0) ∨
       (a≠0 ∧ 4*x^2-x*y-16*(a/putConstant co s)=0))

noncomputable def ExteriorBB (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let E := originE h s
  let x := originX h
  Tiny134 O (E^2) (originA h s) ∧ Tiny134 O (E^2) (shift h s) ∧
    (Reduces O (x/E) 0 ∨ Reduces O (x/E) (1/8) ∨ Reduces O (x/E) (1/4))

noncomputable def InteriorBB (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  x≠0 ∧ ∃ t : ResidueField O, t≠0 ∧
    Reduces O (originA h s/(algebraMap ℂ K s*x^2)) t ∧
    Reduces O (shift h s/x^2) (8*t) ∧ Reduces O (originE h s/x) (4-16*t)

theorem TangentCone.split (c : TangentCone h O s) (p : Constraints h O s)
    (ns : putConstant co s≠0) :
    ExteriorBB h O s ∨ InteriorBB h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  let x := originX h
  let E := originE h s
  let H := shift h s
  let A := originA h s
  have h₀ := p.limits.chart
  have ne : E≠0 := h₀.nzE
  have idE : Reduces O (E/E) 1 := by rw [div_self ne];exact Reduces.one O
  by_cases l : x≠0 ∧ E/x∈O
  · obtain ⟨nx,u⟩ := l
    have idX : Reduces O (x/x) 1 := by rw [div_self nx];exact Reduces.one O
    obtain ⟨hz,ha⟩ := p.bound x nx (as_member idX) u
    let y := residue O ⟨E/x,u⟩
    let z := residue O ⟨H/x^2,hz⟩
    let a := residue O ⟨A/x^2,ha⟩
    have ry : Reduces O (E/x) y := Reduces.self (⟨_,u⟩:O)
    have rz : Reduces O (H/x^2) z := Reduces.self (⟨_,hz⟩:O)
    have ra : Reduces O (A/x^2) a := Reduces.self (⟨_,ha⟩:O)
    obtain ⟨z0,q⟩ := c nx h₀.redX idX ry rz ra co
    rcases q with ⟨za,pol⟩|⟨na,pol⟩
    · left
      have ye : y=8 ∨ y=4 := by
        rw [one_mul,mul_one,mul_one] at pol
        exact (mul_eq_zero.mp pol).imp (fun w => (sub_eq_zero.mp w).symm)
          (fun w => (sub_eq_zero.mp w).symm)
      have yn : y≠0 := by rcases ye with g|g <;> rw [g] <;> norm_num
      have xy := ry.inv yn
      rw [inv_div] at xy
      have ix : x^2/E^2∈O := by rw [←div_pow];exact O.pow_mem (as_member xy) 2
      rw [za,zero_div,mul_zero] at z0
      rw [za] at ra
      rw [z0] at rz
      have a1 := ra.mul (Reduces.self (⟨_,ix⟩ : O))
      have z1 := rz.mul (Reduces.self (⟨_,ix⟩ : O))
      have sr' {u : K} : u/x^2 * (x^2/E^2)=u/E^2 := by
        rw [←mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nx)]
      change Reduces O (A/x^2*(x^2/E^2)) (0*_) at a1
      change Reduces O (H/x^2*(x^2/E^2)) (0*_) at z1
      rw [sr',zero_mul] at a1 z1
      refine ⟨a1,z1,Or.inr ?_⟩
      rcases ye with g|g
      · left;rw [g] at xy;rw [one_div];exact xy
      · right;rw [g] at xy;rw [one_div];exact xy
    · right
      refine ⟨nx,a/putConstant co s,div_ne_zero na ns,?_,?_,?_⟩
      · rw [mul_comm (algebraMap ℂ K s),←div_div]
        exact ra.div (co.specialize s) ns
      · rwa [←z0]
      · have q : y=4-16*(a/putConstant co s) := by linear_combination -pol
        rwa [←q]
  · left
    have tx : Reduces O (x/E) 0 := by
      by_cases zx : x=0
      · rw [zx,zero_div];exact Reduces.zero O
      · exact (swapTiny (show E/x∉O from fun t => l ⟨zx,t⟩)).2
    obtain ⟨hz,ha⟩ := p.bound E ne (as_member tx) (as_member idE)
    let z := residue O ⟨H/E^2,hz⟩
    let a := residue O ⟨A/E^2,ha⟩
    have rz : Reduces O (H/E^2) z := Reduces.self (⟨_,hz⟩:O)
    have ra : Reduces O (A/E^2) a := Reduces.self (⟨_,ha⟩:O)
    obtain ⟨z0,q⟩ := c ne h₀.redE tx idE rz ra co
    have za : a=0 := by
      rcases q with ⟨h,_⟩|⟨na,h⟩
      · exact h
      · have nn : a/putConstant co s≠0 := div_ne_zero na ns
        exact False.elim (nn (by linear_combination -h/16))
    rw [za,zero_div,mul_zero] at z0
    rw [za] at ra
    rw [z0] at rz
    exact ⟨ra,rz,Or.inl tx⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
