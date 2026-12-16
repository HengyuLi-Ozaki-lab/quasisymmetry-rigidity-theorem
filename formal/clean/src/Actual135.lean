import Data135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem actual135 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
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
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    T ≠ 0 → Reduces O T 0 → Reduces O (G/T) 0 → Reduces O (E/T^2) 0 →
    ∃ (s : K) (α β : ResidueField O),
      Side135 O (extend133 h r σ) T (G/T) (E/T^2) s ∧
      Reduces O ((G/T)*(V/G)) (-2) ∧ Reduces O ((G/T)/s) α ∧
      Reduces O ((E/T^2)/s) β ∧ (α=1 ∨ β=1) := by
  intro a A Z J ρ E T V U F L G σ
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro nonT redT redY redZ
  clear rows tan hu nx sm
  have ng : G ≠ 0 := (rates130 h r chart).1
  have tt : Reduces O (T/T) 1 := by rw [div_self nonT]; exact Reduces.one O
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
  have se : Reduces O (E/T) 0 := by
    have a₁ := redZ.mul redT
    rw [pow_two,← div_div,mul_zero,div_mul_cancel₀ _ nonT] at a₁
    exact a₁
  have seed : Seed110 O ρ E T V U F L G T 0 1 0 :=
    ⟨ne,re,nt,nv,nG,by rw [mul_zero]; exact se,tt,redY,p,w1,f1,sol,de⟩
  have j := jets110 co seed
  obtain ⟨sq,_,_,_,_,_,_,_,_,_,_,_,_,smallJ,_⟩ := id chart
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have ri : (algebraMap ℂ K i)^2 = -1 := by rw [← map_pow,sq,map_neg,map_one]
  obtain ⟨_,jj,_,_,d₀,nd₀,rd⟩ := chart130 h r chart
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have nr : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sj : Reduces O (G*A*(E/G^2)) 0 := by
    have val := smallJ.div ((ra.pow 2).mul rd) (mul_ne_zero (pow_ne_zero 2 nr) nd₀)
    rw [zero_div] at val
    change Reduces O (A*J/(a^2*(1/(A*Z)))) 0 at val
    change J = a^2*(E/G^2)*G*(1/(A*Z)) at jj
    have den : a^2*(1/(A*Z)) ≠ 0 :=
      ((ra.pow 2).mul rd).nonzero (mul_ne_zero (pow_ne_zero 2 nr) nd₀)
    rwa [jj,show A*(a^2*(E/G^2)*G*(1/(A*Z))) =
      G*A*(E/G^2)*(a^2*(1/(A*Z))) by ring,mul_div_cancel_right₀ _ den] at val
  have collapse (B : K) : G/T*(B/G)=B/T := by
    rw [mul_comm (G/T),← mul_div_assoc,div_mul_cancel₀ _ ng]
  have jet : ∀ i : ℕ, 14 ≤ i → i ≤ 17 → G/T*extend133 h r σ i ∈ O := by
    intro i hi he
    interval_cases i
    · change G/T*(V/G) ∈ O
      rw [collapse]
      exact as_member j.sv
    · change G/T*(U/G) ∈ O
      rw [collapse]
      exact as_member j.su
    · change G/T*(F/G) ∈ O
      rw [collapse]
      exact as_member j.sf
    · change G/T*(L/G) ∈ O
      rw [collapse]
      exact as_member j.sl
  have mem : ∀ i : ℕ, i < 12 ∨ 17 < i → extend133 h r σ i ∈ O := by
    intro n hn
    have const (c : ℝ) : realInclusion c ∈ O := co (c:ℂ)
    rcases hn with low|high
    · interval_cases n
      · exact co i
      · exact as_member nG
      · exact const m.a
      · exact const m.b
      · exact const m.lam
      · exact const r.K₀
      · exact const (r.p₂ 0)
      · exact const (r.p₂ 1)
      · exact const (r.p₂ 2)
      · exact as_member rA
      · exact as_member rd
      · exact as_member hw
    · by_cases hi : n < 26
      · interval_cases n <;> exact O.zero_mem
      · have rest := extend_mem133 h r co (fun _ => 0) (fun _ => O.zero_mem) n
        unfold extend133 at rest ⊢
        rwa [if_neg hi] at rest ⊢
  have rv : Reduces O (G/T*(V/G)) (-2) := by rw [collapse];simpa using j.sv
  obtain ⟨s,α,β,rx,rz,unit⟩ := ratios134 (O:=O) (x:=G/T) (z:=E/T^2)
    (div_ne_zero ne (pow_ne_zero 2 nonT))
  refine ⟨s,α,β,⟨mem,jet,ri,nonT,div_ne_zero ng nonT,?_,?_,?_,redT,redY,redZ,rA,sj,
    as_member rx,as_member rz⟩,rv,rx,rz,unit⟩
  · exact (mul_div_cancel₀ _ nonT).symm
  · change G/T*(T/G)=1
    rw [collapse,div_self nonT]
  · change (G/T)^2*(E/G^2)=E/T^2
    rw [div_pow,mul_comm,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 ng)]

end QSR.Integration.Ord.AxisField.Lower
