import Coefficient129
import Defect129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem physical129 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let G := a*ρ/(2*A*J)
    ∀ (t μ : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) μ → μ ≠ 0 →
      Regular129 h O ρ G (correct129 h r i (T/G) (E/G^2)) ∧
      ¬ Reduces O (defect129 G Z (test126 G (T/G) (G^2/E) (E/G^2)) (T/G) (E/G^2)
        (correct129 h r i (T/G) (E/G^2))/G^2) 0 := by
  intro a A Z J ρ E T G
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro t μ ng st1 se tiny nμ
  have ban := (exclude128 h r rows st tan hw hu nx sm chart pt drive drifts sol v0 t0 g0
    t μ ng st1 se tiny nμ)
  have sg : Reduces O (G/G) 1 := by rw [div_self ng]; exact Reduces.one O
  obtain ⟨_,_,ne,re,p⟩ := drive
  obtain ⟨w1,f1⟩ := drifts
  obtain ⟨_,nt,nv,nu,nG,nc⟩ := lifts102 h r chart pt
  obtain ⟨de,_,_,_,_,praw⟩ := rates102 h r chart
  rw [praw,t0,add_zero] at p
  rw [t0] at nt
  rw [v0] at nv
  rw [g0] at nG
  have u0 : u₂/d^2=0 := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have aux := p.mul re
    rw [div_mul_cancel₀ _ ne,mul_zero] at aux
    have eq := (((nv.add (two.mul nt)).add nu).add nG).unique aux
    linear_combination eq
  rw [v0,t0,u0] at w1
  rw [v0,t0] at f1
  simp only [mul_zero,zero_add] at w1 f1
  unfold InChart102 at sol
  dsimp only at sol
  rw [v0,t0,g0] at sol
  let V := ρ^2*δ^[2] Z/Z
  let U := ρ^2*δ^[2] J/J
  let F := ρ^3*δ^[3] Z/Z
  let L := ρ^3*δ^[3] J/J
  have seed : Seed110 O ρ E T V U F L G G 0 t 1 :=
    ⟨ne,re,nt,nv,nG,by rw [mul_zero]; exact se,st1,sg,p,w1,f1,sol,de⟩
  have s := seed
  have nu₁ := nμ
  obtain ⟨_,_,nb,nx₀,nd,hb,_,mz,_,_,nz,_,rz,_,_,rate,_⟩ := id chart
  change Z ∈ intrinsic h at mz
  change Z ≠ 0 at nz
  change Reduces O (A*Z) _ at rz
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nZ₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nz nZ₁
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have unit := mul_ne_zero two_ne_zero nx₀
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have iz : Reduces O (1/Z) 0 := by
    have q := (rA.mul (Reduces.one O)).div rz unit
    rwa [mul_div_mul_left _ _ nA,zero_mul,zero_div] at q
  obtain ⟨_,me,mt,_,_,mg⟩ := memory102 h r chart
  obtain ⟨dt,dg⟩ := small119 co ng tiny s.st s.sg s.rv s.rt s.rg s.sol
  have j := jets110 co s
  have vg := j.sv
  rw [zero_sub,← neg_mul] at vg
  obtain ⟨dx,dy⟩ := ratios124 co ng s.ne nu₁ s.st tiny dt dg vg s.rate
  let x := T/G
  let y := G^2/E
  let z := E/G^2
  have yz : y*z=1 := by
    unfold y z
    rw [div_mul_div_cancel₀ s.ne,div_self (pow_ne_zero 2 ng)]
  have rz : Reduces O z (1/μ) := by
    unfold z
    rw [one_div,← inv_div]
    exact tiny.inv nu₁
  have dz : Reduces O (ρ*δ z/G) (-(1/μ)) := by
    have de := congrArg δ yz
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at de
    have eq : ρ*δ z/G= -(ρ*δ y/G)*z*z := by
      linear_combination (ρ*z/G)*de - (ρ*δ z/G)*yz
    rw [eq]
    convert (dy.neg.mul rz).mul rz using 1
    field_simp
  have mX : x ∈ intrinsic h := div_mem mt mg
  have mZ : z ∈ intrinsic h := div_mem me (pow_mem mg 2)
  have p : Flow124 h O ρ G x t ((1/μ+t+2*t^2)/2) := ⟨mX,s.st,dx⟩
  have q : Flow124 h O ρ G z (1/μ) (-(1/μ)) := ⟨mZ,rz,dz⟩
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have sr : Reduces O (ρ/E) 0 := by
    have l := (two.mul ra).mul iz
    rw [mul_zero,mul_one_div] at l
    unfold E
    rw [div_div_eq_mul_div,mul_div_mul_left _ _ nr]
    exact l
  have rho := sr.mul se
  rw [div_mul_div_cancel₀ seed.ne] at rho
  obtain ⟨sW,sA⟩ := basis114 h r co st tan hw hu nx hb nb
  have cr := correct_rate129 h r co i (as_member rho) sA sW p.regular129 q.regular129
  exact ⟨cr,fun hz => ban (obtain129 h co ng nμ p q cr.mem cr.ring cr.diff hz)⟩

end QSR.Integration.Ord.AxisField.Lower

