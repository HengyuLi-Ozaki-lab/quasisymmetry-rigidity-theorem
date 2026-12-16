import Assembly138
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

theorem actual139 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (v1 : z₂/d^2=1) (t0 : u₁/d=0) (g1 : putConstant co (m.a:ℂ)*γ/(2*d)= -1)
    (tan : Tangent69 h O η) :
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
    (∀ j, σ j ∈ O) ∧ G ≠ 0 ∧ Reduces O G (-1) ∧ Reduces O (T/G) 0 ∧
    Reduces O (E/G^2) 0 ∧ Reduces O (V/G) (-1) ∧ Reduces O (U/G) 0 ∧
    Reduces O (F/G) (-1) ∧ Reduces O (L/G) 0 := by
  intro a A Z J ρ E T V U F L G σ
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,_,_,nd,_⟩ := id chart
  obtain ⟨_,_,ne,re,p⟩ := drive
  obtain ⟨scale,rT,rv,ru,rg,_⟩ := lifts102 h r chart pt
  obtain ⟨_,_,dv,du,_,praw⟩ := rates102 h r chart
  obtain ⟨_,_,_,mv,mu,_⟩ := memory102 h r chart
  rw [praw,t0,add_zero] at p
  rw [v1] at rv
  rw [t0] at rT
  rw [g1] at rg
  change Reduces O (η/ρ) d at scale
  change Reduces O G (-1) at rg
  change Reduces O V 1 at rv
  change Reduces O T 0 at rT
  change Reduces O E 0 at re
  change ρ*δ V=F-(1+2*(V-1))*V at dv
  change ρ*δ U=L-(T+2*(V-1))*U at du
  have nq : (-1:ResidueField O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have ng := rg.nonzero nq
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have u0 : u₂/d^2=0 := by
    have aux := p.mul re
    rw [div_mul_cancel₀ _ ne,mul_zero] at aux
    have eq := (((rv.add (r2.mul rT)).add ru).add rg).unique aux
    linear_combination eq
  rw [u0] at ru
  change Reduces O U 0 at ru
  have rV := rv.sub (Reduces.one O)
  rw [sub_self] at rV
  have zero {Y : K} (my : Y ∈ intrinsic h) (small : Reduces O Y 0) :
      Reduces O (ρ*δ Y) 0 := by
    simpa only [div_one] using rate105 h tan nd scale (σ:=1) my (by rw [div_one]; exact small)
  have dv₀ := zero (Y:=V-1) (sub_mem mv (one_mem _)) rV
  rw [map_sub,Derivation.map_one_eq_zero,sub_zero,dv] at dv₀
  have du₀ := zero (Y:=U) mu ru
  rw [du] at du₀
  have lift3 (Y H : K) {z : ResidueField O} (red : Reduces O (η^3*Y/H) z) :
      Reduces O (ρ^3*Y/H) (z/d^3) := by
    have nh := (div_ne_zero_iff.mp (scale.nonzero nd)).1
    convert red.div (scale.pow 3) (pow_ne_zero _ nd) using 1
    rw [div_pow η ρ 3,div_div_eq_mul_div (η^3*Y/H)]
    apply (eq_div_iff (pow_ne_zero 3 nh)).mpr
    ring
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have rF : Reduces O F (z₃/d^3) := lift3 _ Z pZ
  have rL : Reduces O L (u₃/d^3) := lift3 _ J pJ
  have f1 : z₃/d^3=1 := by
    have e := (rF.sub (((Reduces.one O).add (r2.mul rV)).mul rv)).unique dv₀
    linear_combination e
  have l0 : u₃/d^3=0 := by
    have e := (rL.sub ((rT.add (r2.mul rV)).mul ru)).unique du₀
    linear_combination e
  rw [f1] at rF
  rw [l0] at rL
  have rx : Reduces O (T/G) 0 := by simpa only [zero_div] using rT.div rg nq
  have rz : Reduces O (E/G^2) 0 := by simpa only [zero_div] using re.div (rg.pow 2) (pow_ne_zero _ nq)
  have rv' : Reduces O (V/G) (-1) := by simpa using rv.div rg nq
  have ru' : Reduces O (U/G) 0 := by simpa only [zero_div] using ru.div rg nq
  have rf' : Reduces O (F/G) (-1) := by simpa using rF.div rg nq
  have rl' : Reduces O (L/G) 0 := by simpa only [zero_div] using rL.div rg nq
  have mem := (memory131 h r chart).2 (as_member rA) (as_member hw) (as_member rg)
    (as_member rx) (as_member rz) (as_member rv') (as_member ru') (as_member rf') (as_member rl')
  exact ⟨mem,ng,rg,rx,rz,rv',ru',rf',rl'⟩

end QSR.Integration.Ord.AxisField.Lower
