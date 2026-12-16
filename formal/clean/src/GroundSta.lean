import FitSta
import BalanceSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

variable {r : Remaining} {w : ResidueField O}

structure At (h : Ready u m) (O : ValuationSubring K) (w : ResidueField O) : Prop where
  mv : MovingW0j h O (X h)⁻¹ 1
  gn : GainsN1s h O
  cv : X h/k h∈O
  iv : torque h∈O
  rw : Reduces O (W h) w
  sq : 2*w^2+putConstant mv.co ((m.a:ℂ)*(m.b:ℂ))=0

theorem atPole (rows : FieldRows h r) (ends : EndsW0j h) (co : ConstantsIn O)
    (s : StrongEnd h O) : ∃ w, At h O w := by
  obtain ⟨out,bad,mw⟩ := s
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨iv,eq,_,_,_⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨gn,head⟩ := common_checkedT1 r rows expansionFastT1 QSR.Integration.closedY O 1 mv ok
  obtain ⟨w,rw⟩ := datum mw
  exact ⟨w,mv,gn,ok,torsionN1p co mv.st iv,rw,head co w rw⟩

theorem At.curve (b : At h O w) :
    let e := (X h)⁻¹
    let c := q68 h
    ∃ j∈O, 2*(2*W h^2+c)-4*c*e*W h+3*c^2*e^2=e^3*j := by
  have co := b.mv.co
  have nx : X h≠0 := by intro z; exact b.mv.ne (by rw [z,inv_zero])
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have e := as_member b.mv.st
  have sq : Reduces O (2*W h^2+q68 h) 0 := by
    have t := b.sq
    rw [map_mul] at t
    rw [← t]
    simpa only [Nat.cast_ofNat] using ((num O 2).mul (b.rw.pow 2)).add
      ((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ)))
  have mc : q68 h∈intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem (m.a:ℂ)) ((intrinsic h).algebraMap_mem (m.b:ℂ))
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := ll (first_coords h).2.1
  have d := Strong0aa.leading b.mv b.gn
  obtain ⟨v,rv,rb⟩ := d
  have f := prod (pwr (n:=2) b.cv)
    (dif (prod (regular co m.a) (dif (regular co m.lam) (prod (numeral co 2) b.iv)))
         (prod (pwr (n:=2) (regular co m.a)) (pwr (n:=2) e)))
  apply fitting b.mv.toClockW0j b.mv.iw (c_mem h co) (as_member rv) f mc mw (qzero h) _ _ sq
  · rw [Derivation.leibniz_inv,Strong0aa.corr,smul_eq_mul]
    field_simp
    <;> ring
  · have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
    rw [show (X h)⁻¹^2*((X h/k h)^2*(realInclusion m.a*(realInclusion m.lam-2*torque h)-
            realInclusion m.a^2*(k h)⁻¹^2)) = (k h)⁻¹^2*
         (realInclusion m.a*(realInclusion m.lam-2*torque h)-
            realInclusion m.a^2*(k h)⁻¹^2) from by
         rw [←mul_assoc,←mul_pow,←mul_div_assoc,inv_mul_cancel₀ nx,one_div]]
    simp only [div_eq_mul_inv,inv_pow] at law
    linear_combination law

theorem At.readSquare (b : At h O w) :
    sqU h-point h^2∈O := by
  have co := b.mv.co
  obtain ⟨i,_,b0⟩ := Strong0aa.leading b.mv b.gn
  obtain ⟨j,ij,q⟩ := b.curve
  have nx : X h≠0 := by intro z; exact b.mv.ne (by rw [z,inv_zero])
  have nk := inc_ne (curvature_nonzero h)
  have u := balanced (z:=U₀ h) (y:=4*q68 h^2*point h)
    co b.mv.ne (as_member b.mv.te) (c_mem h co) (regular co m.a) b.mv.iw (as_member b0)
    (pwr (n:=2) b.cv) ij (by
      unfold U₀ Strong0aa.bend
      field_simp
      <;> ring) q (by
        rw [scaled]
        unfold U₀
        field_simp
        <;> ring)
  have k := nz h
  convert minus (prod (prod (reciprocal co 16) (pwr (n:=4) (ci h co))) u) using 1
  unfold sqU
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
