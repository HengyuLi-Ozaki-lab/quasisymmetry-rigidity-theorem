import DynamicsAF
import SlopePAF
import SlopeHAF
import SlopeGAF
import LiftAF
import PickAF
import FeedAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem exclude {w v t p c q e Q : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (hp : 3*p=2) (hq : q=0)
    (sq : 145*(putConstant co (m.a:ℂ))^2 + 117*(t*v)^2=0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ep : p=2/3 := by linear_combination (1/3)*hp
  have eq := dq.zero g hq
  let s := -2*(t*v)
  have ssq : 117*s^2+580*(putConstant co (m.a:ℂ))^2=0 := by
    unfold s
    linear_combination 4*sq
  have ns : s≠0 := mul_ne_zero (by norm_num) (mul_ne_zero f.nt f.nv)
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨s₀,sq0,rs⟩ := lift (m.a:ℂ) ssq
  have j := jet2g g st hw hu f dq s₀ rs
  rw [ep,hq,eq] at j
  norm_num at j
  obtain ⟨z0,z1,z2,z3⟩ := measured co rs j
  have hs := co.specialize s₀
  rw [rs] at hs
  obtain ⟨ρ,A,B,C,D,H,F,G,L₀,lP,lN,lJ,ly,lv,lg,li,le,nz⟩ :=
    pick co ns g.ne hs j.u1 j.u2 j.u3 z0 z1 z2 z3 g.tiny
  have ht := f.speed
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  obtain ⟨dw,lp,lx⟩ := feed co g (inv_mul_cancel₀ nx) hw ht f.nt z0 lP le
  have la := fixed ρ (co.specialize (m.a:ℂ))
  have lb := fixed ρ (co.specialize (m.b:ℂ))
  have ll := fixed ρ (co.specialize (m.lam:ℂ))
  have lw := fixed ρ hw
  have lt := fixed ρ ht
  have l5 := fixed ρ (co.specialize (r.K₀:ℂ))
  have l6 := fixed ρ (co.specialize (r.p₂ 0:ℂ))
  have l7 := fixed ρ (co.specialize (r.p₂ 1:ℂ))
  have l8 := fixed ρ (co.specialize (r.p₂ 2:ℂ))
  have rP := tinyP2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightP2j,pow_one] at rP
  have vP := slopeP co sq0 ssq na f.nt ns g.ne rP la lb ll lw lt l5 l6 l7 l8
    lx lP lN lJ ly lv lg li le
  have rH := tinyH2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightH2j,pow_one] at rH
  have vH := slopeH co sq0 ssq na f.nt ns g.ne rH la lb ll lw lt l5 l6 l7 l8
    lx lP lN lJ ly lv lg li le
  have rG := tinyG2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightG2j,pow_one] at rG
  have vG := slopeG co sq0 ssq na f.nt ns g.ne rG la lb ll lw lt l5 l6 l7 l8
    lx lP lN lJ ly lv lg li le
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx : x2g h∈intrinsic h := sub_mem (lo (first_coords h).2.2.2) (lo (first_coords h).2.1)
  have my : y2g h∈intrinsic h := mul_mem (pow_mem (intrinsic_jets h 0).1 2) (mem74 h).1
  have de : δ (X h)⁻¹= -((X h)⁻¹^2*δ (X h)) := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dt := f.dt
  rw [ep] at dt
  exact contradiction co g mx my rfl rs ns dt f.nt dw de lp lP lN lJ ly lv lg li le vP vH vG nz

end QSR.Integration.Ord.AxisField.Lower.CrossAF
