import ErrorHN1
import ErrorPN1
import ErrorGN1
import ActualN1
import MainN1
import CheckPHN1
import CheckGN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {d : ℕ}

theorem realN1 (r : Remaining) (rows : FieldRows h r)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (nu : U h≠0)
    (gx : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (xkW1m h)) (gy : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (ykW1m h)) :
    GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (zkW1m h) ∧ GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 1 (W h) ∧ GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (((k h)⁻¹^2*(U h)⁻¹*V76 h)+2) ∧
    GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (pN1 (U h)⁻¹ (xkW1m h) (ykW1m h) ((k h)⁻¹^2*(U h)⁻¹*V76 h)) ∧ GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 0 (gN1 (U h)⁻¹ (xkW1m h) (ykW1m h) ((k h)⁻¹^2*(U h)⁻¹*V76 h)) ∧
    GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 6 0 (hN1 (U h)⁻¹ (xkW1m h) (ykW1m h) (zkW1m h) (W h) ((k h)⁻¹^2*(U h)⁻¹*V76 h)) := by
  obtain ⟨gz,gw,gv,c⟩ := actualN1 r base st nu gx gy
  refine ⟨gz,gw,gv,?_⟩
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have he := etaRateW1m nu
  have hc : timeW1m (U h)⁻¹ ((k h)⁻¹^2*(U h)⁻¹)= -(ykW1m h)*((k h)⁻¹^2*(U h)⁻¹) := by
    rw [timeMulW1m,timePowW1m,tdotN1,show timeW1m (U h)⁻¹ (U h)⁻¹=(U h)⁻¹*(2*(xkW1m h)-(ykW1m h)) by rw [timeW1m,he]]
    norm_num
    ring
  have gp : read55 h r pW1k = 0 := by
    change 2*(realInclusion m.a)^3*read55 h r originalP59 = 0
    have zz : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [zz,mul_zero]
  have rv := readVW1k h r
  have rx := (readS74 h r).2.1
  have rw' := (readS74 h r).2.2.1
  have lv (n : ℕ) := vjetRealN1 (f:=V76 h) hc he n
  have ll (n : ℕ) := ljetRealN1 (f:=X h) (show (xkW1m h)=(U h)⁻¹*X h from rfl) he n
  constructor
  · have t := (c 4 4 4 remPN1 certPN1).neg
    change GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d _ _ _ (-(_ * (read55 h r pW1k - read55 h r mainPN1))) at t
    have id : read55 h r mainPN1 =
        4*(δ (δ (V76 h))*V76 h+(δ (V76 h))^2-2*δ (V76 h)*V76 h*X h) := by
      rw [←rv,←rx];rfl
    rw [gp,id] at t
    convert t using 1
    simp only [pN1,lv,Function.iterate_succ_apply',Function.iterate_zero_apply]
    unfold xkW1m
    ring
  constructor
  · have gg : read55 h r originalG59 = 0 := by
      change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
      rw [g57_vanish h r rows,zero_div]
    have t := (c 6 6 4 remGN1 certGN1).neg
    change GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d _ _ _ (-(_ * (24*(realInclusion m.a)^5*read55 h r originalG59 -
      read55 h r lW1k * δ (read55 h r pW1k) - read55 h r jW1k * read55 h r pW1k -
      read55 h r mainGW1k - _ * δ (read55 h r pW1k) + _ * (6*read55 h r HP74)))) at t
    have id : read55 h r mainGW1k =
        24*(k h)⁻¹^2*(V76 h)^2*(8*(δ (V76 h))^2-6*δ (V76 h)*V76 h*X h-
        V76 h^2*δ (X h)+4*V76 h^2*X h^2) := by
      rw [←rv,←rx];rfl
    rw [gg,gp,vanish74 h r rows,map_zero,id] at t
    simp only [mul_zero,sub_zero,add_zero] at t
    convert t using 1
    simp only [gN1,lv,ll,Function.iterate_succ_apply',Function.iterate_zero_apply]
    unfold xkW1m
    ring
  · have t := (c 2 5 6 remHW1k certHN1).neg
    change GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d _ _ _ (-(_ * (6*read55 h r HP74-read55 h r mainHW1k))) at t
    have id : read55 h r mainHW1k =
        6*(V76 h)^2*(13*δ (V76 h)*W h+5*(V76 h)^2*(k h)⁻¹^2) -
        48*(realInclusion m.a)^2*fastW1k (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
          (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) := by
      rw [←rv,←rx,←rw'];rfl
    rw [vanish74 h r rows,id] at t
    apply GradeN1.unscale co ((m.a:ℂ)^2) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.a_ne))
    rw [map_pow]
    have na : realInclusion m.a≠0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    have sz : realInclusion m.a^2*(zkW1m h)*((k h)⁻¹^4)= (U h)⁻¹/2 := by
      rw [zkW1m,show realInclusion m.a ^ 2 * ((U h)⁻¹*k h^4/(2* realInclusion m.a^2)) * (k h)⁻¹^4=
        (U h)⁻¹/2*(k h^4*(k h)⁻¹^4)*(realInclusion m.a^2*(realInclusion m.a^2)⁻¹) by
          simp only [div_eq_mul_inv,mul_inv_rev];ring,
        ←mul_pow,mul_inv_cancel₀ nk,one_pow,mul_one,mul_inv_cancel₀ (pow_ne_zero _ na),mul_one]
    convert t using 1
    simp only [hN1,lv,ll,Function.iterate_succ_apply',Function.iterate_zero_apply,fastW1k]
    unfold xkW1m
    change realInclusion m.a ^ 2 * _=_
    linear_combination (12*(k h)⁻¹^2*(U h)⁻¹^4*(V76 h)^2*
      (13*δ (V76 h)*W h+5*(V76 h)^2*(k h)⁻¹^2)) * sz

end QSR.Integration.Ord.AxisField.Lower
