import MoveTM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem Label.chart {F : Type} [Field F] {χ v : F} (c : Label χ v) :
    Chart χ 0 v := by
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a,rfl,b⟩
  exact Or.inr (Or.inl ⟨a,rfl,b⟩)

theorem small_shift {F : Type} [Field F] [CharZero F] {d : F}
    (pr : PosIW1i d) (ps : PosIW1i (2-d)) :
    d≠5 ∧ d+1≠5 ∧ d+2≠5 ∧ PosIW1i (d+1) ∧ PosIW1i (d+2) := by
  obtain ⟨v,hv,rfl⟩ := pr
  obtain ⟨s,hs,j⟩ := ps
  have q : 2-v=s := by exact_mod_cast j
  have n : v<2 := by linarith
  exact ⟨by exact_mod_cast (show v≠5 by linarith),
    by exact_mod_cast (show v+1≠5 by linarith),
    by exact_mod_cast (show v+2≠5 by linarith),
    ⟨v+1,by positivity,by push_cast;rfl⟩,⟨v+2,by positivity,by push_cast;rfl⟩⟩

theorem bottom_x (s : Site h r O χ)
    {A B₀ : ResidueField O} (pd : PosIW1i d) (n5 : d≠5)
    (q : d*B₀=2*putConstant s.co χ*A)
    (z : stepR (putConstant s.co (m.a:ℂ)) (putConstant s.co (m.b:ℂ))
      (putConstant s.co (m.lam:ℂ)) (putConstant s.co (r.p₂ 0:ℂ)) 0
      (putConstant s.co (r.p₂ 2:ℂ)) (putConstant s.co χ) 0 d A B₀ 0 0=0) :
    A=0 ∧ B₀=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  have chart := s.lab.chart.map (putConstant s.co)
  rw [map_zero] at chart
  have j := CommonTL.vanish (K0:=0) (m2:=0) (f2:=0) chart ((map_ne_zero φ).mpr m.a_ne)
    profile pd n5 q z (by unfold stepH;ring)
  exact ⟨j.1,j.2.1⟩

theorem bottom_t (s : Site h r O χ)
    {C : ResidueField O} (pd : PosIW1i d) (n5 : d≠5)
    (z : stepH (putConstant s.co (m.a:ℂ)) (putConstant s.co (m.b:ℂ))
      (putConstant s.co (m.lam:ℂ)) (putConstant s.co (r.K₀:ℂ))
      (putConstant s.co (r.p₂ 0:ℂ)) 0 (putConstant s.co (r.p₂ 2:ℂ))
      (putConstant s.co (r.m₂ 2:ℂ)) (putConstant s.co (r.f₃ 2:ℂ))
      (putConstant s.co χ) 0 d 0 0 C 0=0) :
    C=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  have chart := s.lab.chart.map (putConstant s.co)
  rw [map_zero] at chart
  have j := CommonTL.vanish chart ((map_ne_zero φ).mpr m.a_ne)
    profile pd n5 (by ring) (by unfold stepR;ring) z
  exact j.2.2

theorem sqjet (g : CommonTL.Jet p x v y) :
    CommonTL.Jet p (x^2) (v^2) (2*v*y) := by
  convert g.mul g using 1 <;> ring

theorem cubejet (g : CommonTL.Jet p x v y) :
    CommonTL.Jet p (x^3) (v^3) (3*v^2*y) := by
  convert (sqjet g).mul g using 1 <;> ring

theorem raw_transport (s : Site h r O χ) {A B₀ : ResidueField O} (g : Motion p (eps h))
    (j : CommonTL.Jet p (rawX h 0) (-1) A)
    (k₀ : CommonTL.Jet p (rawU h) (putConstant s.co χ) B₀) :
    d*B₀=2*putConstant s.co χ*A := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have jt := derive k₀ (mul_mem (pow_mem g.clock.me 2) (pow_mem mk 2)) g
  have expr := ((p.lit 2).mul (g.de.add j)).mul k₀
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have fr := (jt.sub expr).zero_rate (by
    rw [act,rawU,rawX,Function.iterate_zero_apply,pow_one,
      Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,dk]
    convert Reduces.zero O using 1
    ring)
  rw [Nat.cast_ofNat] at fr
  linear_combination fr

theorem twoWay (g : Clock h O E)
    {x y : K} (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0)
    (de : (δ E-1)/E^2∈O)
    (stop : ∀ {ρ : K} {d : ResidueField O} {p : Panel h O ρ d}, Motion p E →
      PosIW1i d → PosIW1i (2-d) → ∀ A B₀, Reduces O (x/ρ) A →
      Reduces O (y/ρ) B₀ → A=0 ∧ B₀=0) :
    x/E^2∈O ∧ y/E^2∈O := by
  by_contra bad
  have nv := pow_ne_zero 2 g.ne
  obtain ⟨ρ,nr,choice,ix,iy,_,small⟩ := CommonTF.select (x:=x) (y:=y) (z:=y) O nv
    (fun h => bad ⟨h.1,h.2.1⟩)
  have mr : ρ∈intrinsic h := CommonTF.pick choice mx my my
  have sr : Reduces O ρ 0 :=
    CommonTF.pick (P:=fun z => Reduces O z 0) choice sx sy sy
  obtain ⟨d,p,w,pd,ps⟩ := scale g nr mr sr small de
  obtain ⟨A,jx⟩ := EqualAD.datum _ ix
  obtain ⟨B₀,jy⟩ := EqualAD.datum _ iy
  obtain ⟨rfl,rfl⟩ := stop w pd ps A B₀ jx jy
  have v : Reduces O (ρ/ρ) 0 := CommonTF.pick (P:=fun z => Reduces O (z/ρ) 0) choice jx jy jy
  rw [div_self nr] at v
  exact one_ne_zero ((Reduces.one O).unique v)

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
