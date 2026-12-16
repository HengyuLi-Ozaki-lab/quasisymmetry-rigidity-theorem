import ValueStb

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StrongRead
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa

noncomputable def torsion (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  (63*r.K₀*m.a*m.b+27*m.a*m.b*m.lam+216*m.a*r.f₃ 0-576*m.a*r.m₂ 0-
   144*m.b*r.f₃ 2+432*m.b*r.m₂ 2-m.a*((tag m r)^2+92*tag m r+280))/(36*m.a*m.b)

theorem extract_value {E : Type} [Field E] [CharZero E] (φ : ℝ →+* E)
    {w t c s : E} (pr : profile m r) (sl : StrongLabels m r)
    (sq : 2*w^2+φ m.a*φ m.b=0)
    (eq : readH (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2))
      (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2))
      (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) w t (-4*c) c (2*c) (8*c)
      s (-s) 0=0) : t=φ (torsion m r) := by
  have na := (map_ne_zero φ).mpr m.a_ne
  have nw : w≠0 := by
    intro hw
    rw [hw,zero_pow (by decide : 2≠0),mul_zero,zero_add] at sq
    exact (map_ne_zero φ).mpr m.laws.elliptic.ne' ((map_mul φ _ _).trans sq)
  have ξ : tag m r = 4*r.p₂ 0-2*(m.b*r.p₂ 2/m.a)-m.b*m.lam := by unfold tag;ring
  unfold profile at pr
  dsimp only at pr
  have pp : 12*r.p₂ 0-(5*tag m r-22)-6*m.b*m.lam=0 := by
    rw [ξ]
    linear_combination 12*pr.2.1
  have rr : 6*m.b*r.p₂ 2-m.a*(2*tag m r-22+3*m.b*m.lam)=0 := by
    rw [ξ]
    have v := pr.2.2
    rw [div_eq_iff m.a_ne] at v
    linear_combination 6*v
  rw [pr.1,map_zero] at eq
  have rp := congrArg φ pp
  have rq := congrArg φ rr
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat] at rp rq

  have od : m.a*(r.f₃ 1-3*r.m₂ 1)-m.b*r.f₃ 3=0 := by
    have l := sl.1
    unfold Label0z.D at l
    have k := m.a_ne
    field_simp at l
    linear_combination l
  have u := congrArg φ od
  simp only [map_mul,map_sub,map_zero,map_ofNat] at u
  have rel := value na sq rp rq u eq
  unfold torsion
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_div₀]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) na)
    ((map_ne_zero φ).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')))]
  linear_combination rel

theorem specialize (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) : Reduces O (torque h) (putConstant co (torsion m r:ℂ)) := by
  have lab := strong rows ends co s
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨out,bad,mw⟩ := s
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨iv,eq,d,md,sq⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨gn,head⟩ := common_checkedT1 r rows expansionFastT1 QSR.Integration.closedY O 1 mv ok
  obtain ⟨w,rw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  have hp := head co w rw
  have pr := (endpointW0r h r rows ends co out bad mw gn rw hp).1
  have it : torque h∈O := torsionN1p co mv.st iv
  obtain ⟨t,rt⟩ : ∃ t, Reduces O (torque h) t := ⟨_,Reduces.self (⟨_,it⟩:O)⟩
  obtain ⟨s,rs⟩ : ∃ s, Reduces O (δ (torque h)/(X h)⁻¹) s :=
    ⟨_,Reduces.self (⟨_,torque_fit mv ok gn⟩:O)⟩
  obtain ⟨c,rc,rb⟩ := Strong0aa.leading mv gn
  obtain ⟨d2,d3,d4⟩ := jets mv rc
  obtain ⟨t2,t3⟩ := torque_jets mv rs
  have sc := fit_scaled h r mv (physicalT1 r rows mv ok) it rc rb rs
  have rd := gridH (D4:=dx4 h (X h)⁻¹) h r co rw rt rb rc d2 d3 rs t2 t3
  have z := rd.unique (final_read r rows mv ok sc)
  rw [map_mul] at hp
  rw [extract_value ((putConstant co).comp Complex.ofRealHom) pr lab hp z] at rt
  exact rt


end QSR.Integration.Ord.AxisField.Lower.StrongRead
