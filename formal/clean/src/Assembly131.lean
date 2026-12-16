import Reduce131
import TargetForm131
import Memory131
import Drive131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 56000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem three131 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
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
      let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
        (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
        (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2)
        ((ρ^2*δ^[2] Z/Z)/G) ((ρ^2*δ^[2] J/J)/G) ((ρ^3*δ^[3] Z/Z)/G) ((ρ^3*δ^[3] J/J)/G)
      ¬ (Error130 O G (rowP131.eval σ) ∧ Error130 O G (rowM131.eval σ) ∧
        Error130 O G (rowN131.eval σ)) := by
  intro a A Z J ρ E T G
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro t μ ng st1 se tiny nμ
  have ban := (physical129 h r rows st tan hw hu nx sm chart pt drive drifts sol v0 t0 g0
    t μ ng st1 se tiny nμ).2
  intro σ raw
  have sg : Reduces O (G/G) 1 := by rw [div_self ng]; exact Reduces.one O
  obtain ⟨_,_,ne,re,p⟩ := drive
  obtain ⟨w1,f1⟩ := drifts
  obtain ⟨scale,nt,nv,nu,nG,_⟩ := lifts102 h r chart pt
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
  obtain ⟨sq,_,_,_,nd,_,_,_,_,_,nz,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have j := jets110 co seed
  have yz : G^2/E*(E/G^2)=1 := by
    rw [div_mul_div_cancel₀ ne,div_self (pow_ne_zero 2 ng)]
  have iz : 1/Z=A*(1/(A*Z)) := by
    change Z ≠ 0 at nz
    field_simp
  have rz : Reduces O (E/G^2) (1/μ) := by
    rw [one_div,← inv_div]
    exact tiny.inv nμ
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  obtain ⟨mi,om⟩ := memory131 h r chart
  have mem : ∀ j, σ j ∈ O := om (as_member rA) (as_member hw) (as_member nG)
    (as_member st1) (as_member rz) (as_member j.sv) (as_member j.su) (as_member j.sf)
    (as_member j.sl)
  have target := target_form131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G) (G^2/E) Z yz iz
  exact ban (reduce131 h (σ:=σ) co tan nd scale mi mem nG ng rA ri ra na
    (actual_drive131 h r chart) target raw.1 raw.2.1 raw.2.2)

end QSR.Integration.Ord.AxisField.Lower

