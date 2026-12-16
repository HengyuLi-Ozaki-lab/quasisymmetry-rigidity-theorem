import Linear119
import Modes119
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem top119 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O (J/Z*G/E) 0 →
    Top114 h O ρ E G Z (disc94 h r) a I (read55 h r topP106) (read55 h r topH106)
      (read55 h r topG106) := by
  intro a A Z J ρ E T V U F L G c n C N I seed ng tiny jy
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,nb,nx₀,nd,hb,_,mz,_,_,nz,_,rz,_,_,rate,_⟩ := id chart
  change Z ∈ intrinsic h at mz
  change Z ≠ 0 at nz
  change Reduces O (A*Z) _ at rz
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nZ₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nz nZ₁
  have clock : ρ*δ Z=Z := div_mul_cancel₀ _ nZ₁
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have unit := mul_ne_zero two_ne_zero nx₀
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have iz : Reduces O (1/Z) 0 := by
    have q := (rA.mul (Reduces.one O)).div rz unit
    rwa [mul_div_mul_left _ _ nA,zero_mul,zero_div] at q
  have sr : Reduces O (ρ/E) 0 := by
    have q := (two.mul ra).mul iz
    rw [mul_zero,mul_one_div] at q
    unfold E
    rw [div_div_eq_mul_div,mul_div_mul_left _ _ nr]
    exact q
  have mg := (memory102 h r chart).2.2.2.2.2
  have j := jets110 co seed
  have dg := (small119 co ng tiny seed.st seed.sg seed.rv seed.rt seed.rg seed.sol).2
  obtain ⟨sW,sA⟩ := basis114 h r co st tan hw hu nx hb nb
  obtain ⟨sx,sy,sq,sr0,ss,sm0,sn⟩ := slow_list114 h r co sW sA
  obtain ⟨ep,eh,eg⟩ := trio114 h r chart
  obtain ⟨sp,sh,sg⟩ := remainder114 h r rows st tan hw hu nx sm chart seed.ne seed.rg
  refine combine114 h r st tan hw hu nx sm chart seed.ne seed.re seed.rg seed.rt seed.rv j.u sp sh sg ?_
  exact linear119 h co nz clock mz iz sr ng seed.rg mg dg jy tiny seed.rt j.u j.sv
    (slow_constant114 h co i) sx sy sq sr0 ss sm0 sn ep eh eg


theorem observed119 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O C 1 →
    N ∈ intrinsic h ∧ C ∈ intrinsic h ∧ Reduces O N 1 ∧
    Reduces O ((ρ*δ N+N-1)/E) 0 ∧ Reduces O ((ρ*δ C+C-1)/E) 0 ∧
    Reduces O ((J/Z)*G/E) 0 ∧
    Mode114 h O ρ E G 1 c ∧ Mode114 h O ρ E G 2 n ∧
    Mode114 h O ρ E G 1 (a*W h/Z) ∧
    Mode114 h O ρ E G 1 (I*a/Z*read55 h r part101H2) ∧
    Mode114 h O ρ E G 1 (a/Z*read55 h r part101H5) ∧
    Top114 h O ρ E G Z (disc94 h r) a I (read55 h r topP106) (read55 h r topH106)
      (read55 h r topG106) := by
  intro a A Z J ρ E T V U F L G c n C N I s ng tiny rc
  obtain ⟨mn,mc,rn,dn,dc,jy,a1,a2,a3,a4,a5⟩ :=
    modes119 h r st tan hw hu nx sm chart s ng tiny rc
  exact ⟨mn,mc,rn,dn,dc,jy,a1,a2,a3,a4,a5,
    top119 h r rows st tan hw hu nx sm chart s ng tiny jy⟩

end QSR.Integration.Ord.AxisField.Lower

