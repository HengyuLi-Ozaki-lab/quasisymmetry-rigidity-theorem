import MeasureHW1j
import ResidueHW1j
import CheckedHW1j
import ScaleW1jS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem headHW1j (r : Remaining) (rows : FieldRows h r) (g : MovingW1i h O η R)
    (co : ConstantsIn O) {C : ℂ} (sq : C^2 = -4*(m.a:ℂ)^2)
    (bad : X h/k h ∉ O) (mL : offsetW1j h C ∈ intrinsic h)
    {z : ResidueField O} (vz : Reduces O (offsetW1j h C/(η*k h^2)) z) :
    8*z*(R-1)*(R+4)=putConstant co C*(R-4) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let I₀ := C/(2*(m.a:ℂ))
  let ii := algebraMap ℂ K I₀
  let A := algebraMap ℂ K C
  let a := realInclusion m.a
  let k₀ := k h
  let t := k₀⁻¹
  let x := X h
  let s := η*k₀^2
  let L := offsetW1j h C
  let v := V76 h
  have na0 : (m.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr na0
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have ni : I₀^2 = -1 := by
    unfold I₀
    rw [div_pow,sq,mul_pow]
    field_simp
    <;> ring
  have phase : ii^2 = -1 := by
    unfold ii
    rw [←map_pow,ni,map_neg,map_one]
  have hc : 2*a*ii=A := by
    have iden : 2*(m.a:ℂ)*I₀=C := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero na0)
    have e := congrArg (algebraMap ℂ K) iden
    rw [map_mul,map_mul,map_ofNat] at e
    exact e
  have nk : k₀≠0 := inc_ne (curvature_nonzero h)
  have small : Reduces O (η*k₀) 0 := by
    obtain ⟨v',one,_,sm⟩ := pole_inverse bad
    refine ⟨v',?_,sm⟩
    rw [eq_inv_of_mul_eq_one_left g.one,←div_eq_inv_mul,←inv_div]
    exact eq_inv_of_mul_eq_one_left one
  obtain ⟨rE,rF⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have rG := xthirdW1jS g
  obtain ⟨rT,rQ,rN⟩ := smallW1jS g mL vz
  let σ := slotsHW1j ii (W h) a (q68 h) (realInclusion m.lam) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (η*k₀) (η^2*δ x) (η^3*δ (δ x)) (η^4*δ (δ (δ x))) t
    (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
    (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
    (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
    (L/s) (η*δ L/s) (η^2*δ (δ L)/s) (η^3*δ (δ (δ L))/s)
  have mem : ∀ j, σ j ∈ O := by
    have mw : W h ∈ FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
    have mc : q68 h ∈ O := O.mul_mem _ _ (co _) (co _)
    unfold σ
    apply memSlotsHW1j
    · exact co _
    · exact g.base _ mw
    · exact as_member ra
    · exact mc
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact as_member small
    · exact as_member rE
    · exact as_member rF
    · exact as_member rG
    · exact as_member g.st
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact co _
    · exact as_member vz
    · exact as_member rT
    · exact as_member rQ
    · exact as_member rN
  have side : Side138 O σ :=
    ⟨mem,phase,mul_ne_zero g.ne nk,inv_ne_zero nk,g.st,small⟩
  obtain ⟨hM,hJ,hY⟩ := dOffsetW1j h C
  have zero : polyHW1j.eval σ = 0 :=
    measureHW1j ii (W h) a (q68 h) (realInclusion m.lam) (realInclusion r.K₀)
      (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
      (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
      (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
      k₀ t η x (δ x) (δ (δ x)) (δ (δ (δ x))) v (δ v) (δ (δ v)) (δ (δ (δ v)))
      A L (δ L) (δ (δ L)) (δ (δ (δ L))) nk g.ne (mul_inv_cancel₀ nk)
      g.one hc rfl hM hJ hY (exactHW1j_zero h r rows)
  have rA : Reduces O (AHW1j.eval σ) (putConstant co C) := by
    rw [AHW1j_eval]
    change Reduces O (2*a*ii) _
    rw [hc]
    exact co.specialize _
  exact residueHW1j co side checkedHW1j zero ra na rA g.pos rE rF rG vz rT rQ rN

end QSR.Integration.Ord.AxisField.Lower
