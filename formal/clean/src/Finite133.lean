import Actual133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def Backed133 (row : Form65) : Prop :=
  ∃ (jet full : Form65) (c b am n : ℕ) (imag : Bool), c ≠ 0 ∧
    jet.eval (actual132 h r) = 0 ∧
    exact133 (comp133 jet (multiplier133 c b am n imag) full)=true ∧
    test131 (.add full (.mul (.lit (-1)) row))=true ∧ smallSlots133 row = true

variable {O : ValuationSubring K} {η : K}

theorem backed_error133 (co : ConstantsIn O) {σ : ℕ → K} (mem : ∀ j, σ j ∈ O)
    (sg : Reduces O (σ 1) 0) (sa : Reduces O (σ 9) 0) (sq : σ 0 ^ 2 = -1)
    (ng : σ 1 ≠ 0) (na : σ 2 ≠ 0) (nA : σ 9 ≠ 0) (nd : σ 10 ≠ 0) (nz : σ 13 ≠ 0)
    (law : ∀ j, (L133 j).eval (extend133 h r σ) =
      t133.eval (extend133 h r σ)^hd133 j*actual132 h r j) (p : Form65)
    (cert : Backed133 h r p) : Error130 O (σ 1) (p.eval σ) := by
  obtain ⟨jet,full,c,b,am,n,im,nc,zero,eq,tail,ok⟩ := cert
  have nzM := nzMultiplier133 (σ:=extend133 h r σ) sq ng na nA nd nz c b am n im nc
  have z := lift133 h r (σ:=extend133 h r σ) sq jet _ full law zero nzM eq
  exact truncate133 h r co mem sg sa sq p full z ok tail

theorem exclude133 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (cp : Backed133 h r rowP131) (cm : Backed133 h r rowM131) (cn : Backed133 h r rowN131)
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
      False := by
  intro a A Z J ρ E T G
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro t μ ng st1 se tiny nμ
  have ban := (three131 h r rows st tan hw hu nx sm chart pt drive drifts sol v0 t0 g0
    t μ ng st1 se tiny nμ)
  let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
        (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
        (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2)
        ((ρ^2*δ^[2] Z/Z)/G) ((ρ^2*δ^[2] J/J)/G) ((ρ^3*δ^[3] Z/Z)/G) ((ρ^3*δ^[3] J/J)/G)
  have sg : Reduces O (G/G) 1 := by rw [div_self ng]; exact Reduces.one O
  obtain ⟨_,_,ne,re,p⟩ := drive
  obtain ⟨w1,f1⟩ := drifts
  obtain ⟨_,nt,nv,nu,nG,_⟩ := lifts102 h r chart pt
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
  obtain ⟨sq,_,_,_,_,_,_,_,_,_,nz,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have j := jets110 co seed
  have rz : Reduces O (E/G^2) (1/μ) := by
    rw [one_div,← inv_div]
    exact tiny.inv nμ
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  obtain ⟨_,om⟩ := memory131 h r chart
  have mem : ∀ j, σ j ∈ O := om (as_member rA) (as_member hw) (as_member nG)
    (as_member st1) (as_member rz) (as_member j.sv) (as_member j.su) (as_member j.sf)
    (as_member j.sl)
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nd : 1/(A*Z) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  have q := backed_error133 h r co (σ:=σ) mem nG rA ri ng na nA nd nz₀
    (substitution133 h r chart)
  exact ban ⟨q _ cp,q _ cm,q _ cn⟩

end QSR.Integration.Ord.AxisField.Lower

