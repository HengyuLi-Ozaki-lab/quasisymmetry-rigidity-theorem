import NormalW1f
import PhysicalW1f
import RatesW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

theorem eliminateW1f (r : Remaining) (rows : FieldRows h r) (curve : CurveFastW1b h)
    (clock : ClockW1c h) (fast : FastTwo h (k h) (X h)) (ex : ExactW1e h) : False := by
  obtain ⟨O,inc,out,-⟩ := fast.2.2.1
  obtain ⟨U,C,nu,nc,np,_,rc,dj,eq,du,dc⟩ := ex
  let x := δ (k h)
  let ε := x⁻¹
  let s := k h*ε
  let y := ε^2*(k h*δ^[2] (k h))
  let z := ε^3*(k h^2*δ^[3] (k h))
  let t := ε^4*(k h^3*δ^[4] (k h))
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  have lg := tangentLogW1e h clock inc out
  have bad := (curve.2 O inc out).1
  obtain ⟨e,one,_,small⟩ := pole_inverse bad
  have se : Reduces O ε 0 := ⟨e,eq_inv_of_mul_eq_one_left one,small⟩
  have dk : δ (k h) ≠ 0 := right_ne_zero_of_mul (one.trans_ne one_ne_zero)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have n4 : 1+U^2/4≠0 := by
    intro zero
    apply mul_ne_zero (pow_ne_zero 2 nu) (pow_ne_zero 2 np)
    linear_combination eq+8*zero
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have lo : Positions h ≤ intrinsic h := by
    have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    refine le_trans ?_ low
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact (first_coords h).1
    · exact (first_coords h).2.1
  have cl (v : K) (mv : v∈Positions h) : Df s v ∈ Positions h := by
    have p := mul_mem mk (curve.1 v mv)
    rw [div_eq_mul_inv,mul_comm (δ v),←mul_assoc] at p
    exact p
  have mu : U∈Positions h := dj ▸ (show k h^3*(δ (j h)/δ (k h))∈Positions h from
    mul_mem (pow_mem mk 3) (curve.1 _ mj))
  have mc : C∈Positions h := by
    have v : C=Df s U / (U*(1+U^2/4)) := by
      apply (eq_div_iff (mul_ne_zero nu n4)).mpr
      change Df s U=_ at du
      rw [du]
      ring
    rw [v]
    exact div_mem (cl _ mu) (mul_mem mu (add_mem (one_mem _) (div_mem (pow_mem mu 2) (natCast_mem _ 4))))
  have mx := intrinsic_stable h _ (lo mk)
  have m2 := intrinsic_stable h _ mx
  have my : y∈intrinsic h := mul_mem (pow_mem (inv_mem mx) 2) (mul_mem (lo mk) m2)
  have mz : z∈intrinsic h := mul_mem (pow_mem (inv_mem mx) 3)
    (mul_mem (pow_mem (lo mk) 2) (intrinsic_stable h _ m2))
  have jet (n : ℕ) : ε^(n+1)*(k h^n*δ^[n+1] (k h)) ∈ O := by
    rw [mul_left_comm]
    exact O.toSubring.mul_mem (O.pow_mem (inc _ mk) n) ((clock O inc out).2 _).1
  have oy : y∈O := by simpa only [pow_one] using jet 1
  have ma : realInclusion mark.a∈Positions h := (Positions h).algebraMap_mem _
  have mb : realInclusion mark.b∈Positions h := (Positions h).algebraMap_mem _
  have da (z : ℝ) : Df s (realInclusion z)=0 := by
    unfold Df
    rw [show δ (realInclusion z)=0 from Derivation.map_algebraMap _ (z:ℂ),mul_zero]
  have dj' : k h^2*Df s (j h)=U := by
    rw [←dj,div_eq_mul_inv]; unfold Df s ε x; ring
  have uu : ε*(k h^3*δ (j h))=U := by rw [←dj,div_eq_mul_inv]; unfold ε x; ring
  obtain ⟨d₀,dx,dy,dz,d,dv,dw⟩ := ratesW1f (k h) (j h) dk
  change Df s U=_ at du
  change Df s C=_ at dc
  change Df s (ε*(k h^3*δ (j h)))=_ at d
  rw [uu] at d
  obtain ⟨v,w,r'⟩ := jetmatchW1f eq du dc dy dz d dv dw
  obtain ⟨p,g⟩ := physicalW1f h r rows curve clock inc out co
  unfold ε x at uu
  rw [uu,v,w] at p
  rw [uu,v,w,r'] at g
  apply endW1f h dk nc np rc
  exact normalW1f inc lo lg cl ma mb mk mj mu mc mx my mz oy (jet 2) (jet 3)
    ((map_ne_zero _).mpr mark.a_ne) nk nu nc np n4 dk se eq (da _) (da _) dj' du dc d₀ dx dy dz p g

end QSR.Integration.Ord.AxisField.Lower
