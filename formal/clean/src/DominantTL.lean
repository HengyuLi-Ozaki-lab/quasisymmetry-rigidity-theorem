import MatrixTL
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
namespace CommonTL
open FaceZ





open CommonTF (Clock frame_x)
open CommonTB EndW0r Time0s Time0t Bound0y
variable {E ρ η : K} {R Z T : ResidueField O} {χ t : ℂ} {r : Remaining}

variable {d j A B₀ C : ResidueField O}

noncomputable def dx (h : Ready u m) := eps h*X h-turn (-1)
noncomputable def du (h : Ready u m) (χ : ℂ) := eps h^2*k h^2-turn χ
noncomputable def dv (h : Ready u m) (t : ℂ) := eps h*torque h-turn t

theorem Scene.jet (z : Scene h r O χ t) (p : Panel h O ρ d)
    (dr : Reduces O (eps h*δ ρ/ρ) d)
    (s : Reduces O (eps h/ρ) j) (x : Reduces O (dx h/ρ) A)
    (u : Reduces O (du h χ/ρ) B₀) (v : Reduces O (dv h t/ρ) C) :
    Flight p (eps h) j (putConstant z.co χ) (putConstant z.co t) A B₀ C := by
  have sy := smulW1f z.clock.se (as_member s)
  rw [←mul_div_assoc,←sq] at sy
  have e := smulW1f sy z.rem
  rw [mul_comm,div_mul_div_cancel₀ (pow_ne_zero 2 z.clock.ne)] at e
  exact ⟨⟨z.clock,dr,s,1,(map_one _).symm,by rw [turn,map_one];exact e⟩,
    z.part,⟨-1,by rw [map_neg,map_one],x⟩,⟨χ,rfl,u⟩,⟨t,rfl,v⟩⟩

theorem Scene.reduce (z : Scene h r O χ t) (rows : FieldRows h r)
    (p : Panel h O ρ d) (pd : PosIW1i d) (n5 : d≠5)
    (g : Flight p (eps h) 0 (putConstant z.co χ) (putConstant z.co t) A B₀ C) :
    A=0 ∧ B₀=0 ∧ C=0 := by
  letI : CharZero (ResidueField O) := z.co.characteristic
  let φ := (putConstant z.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  exact vanish (z.law.map (putConstant z.co)) ((map_ne_zero φ).mpr m.a_ne) profile
    pd n5 g.transport (g.stepR z.spot r rows) (g.stepH z.spot r rows)

theorem Scene.bound (z : Scene h r O χ t) (rows : FieldRows h r) :
    dx h/eps h∈O ∧ du h χ/eps h∈O ∧ dv h t/eps h∈O := by
  letI : CharZero (ResidueField O) := z.co.characteristic
  by_contra ng
  have ne := z.clock.ne
  have me := z.clock.me
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  obtain ⟨ρ,nr,choice,sx,su,sv,small⟩ := CommonTF.select O ne ng
  have mr : ρ∈intrinsic h := CommonTF.pick choice
    (sub_mem (mul_mem me (frame_x h)) ((intrinsic h).algebraMap_mem (-1)))
    (sub_mem (mul_mem (pow_mem me 2) (pow_mem mk 2)) ((intrinsic h).algebraMap_mem χ))
    (sub_mem (mul_mem me (torsion_mem h)) ((intrinsic h).algebraMap_mem t))
  have regular {w : K} {c : ℂ} (y : Reduces O w (putConstant z.co c)) :
      Reduces O (w-turn c) 0 := by
    have q := y.sub (z.co.specialize c)
    rwa [sub_self] at q
  have zr : Reduces O ρ 0 := CommonTF.pick (P:=fun y => Reduces O y 0) choice
    (regular (w:=eps h*X h) (c:=-1) (by rw [map_neg,map_one];exact z.rx)) (regular z.ru) (regular z.rt)
  obtain ⟨d,dr⟩ := EqualAD.datum _ (z.clock.log _ mr)
  have pd := z.clock.strict _ mr nr zr _ dr
  have q : Reduces O (eps h*δ (eps h/ρ)/(eps h/ρ)) (1-d) := by
    convert z.clock.de.sub dr using 1
    rw [div_eq_mul_inv (eps h) ρ,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hd := z.clock.strict _ (div_mem me mr) (div_ne_zero ne nr) small _ q
  have n5 : d≠5 := by
    intro eq
    obtain ⟨a,ha,u⟩ := hd
    rw [eq] at u
    have f : (1:ℚ)-5=a := by exact_mod_cast u
    linarith
  let p : Panel h O ρ d := ⟨z.co,zr,nr,mr⟩
  obtain ⟨A,rx⟩ := EqualAD.datum _ sx
  obtain ⟨B₀,ru⟩ := EqualAD.datum _ su
  obtain ⟨C,rv⟩ := EqualAD.datum _ sv
  obtain ⟨rfl,rfl,rfl⟩ := z.reduce rows p pd n5 (z.jet p dr small rx ru rv)
  have g : Reduces O (ρ/ρ) 0 :=
    CommonTF.pick (P:=fun y => Reduces O (y/ρ) 0) choice rx ru rv
  rw [div_self nr] at g
  exact one_ne_zero ((Reduces.one O).unique g)

theorem Scene.order (z : Scene h r O χ t) (rows : FieldRows h r) :
    ∃ (p : Panel h O (eps h) 1) (A B₀ C : ResidueField O),
      Flight p (eps h) 1 (putConstant z.co χ) (putConstant z.co t) A B₀ C ∧
      Reduces O (dx h/eps h) A ∧ Reduces O (du h χ/eps h) B₀ ∧ Reduces O (dv h t/eps h) C := by
  have ne := z.clock.ne
  obtain ⟨i,j,k⟩ := z.bound rows
  obtain ⟨A,x⟩ := EqualAD.datum _ i
  obtain ⟨B₀,u⟩ := EqualAD.datum _ j
  obtain ⟨C,v⟩ := EqualAD.datum _ k
  let p : Panel h O (eps h) 1 := ⟨z.co,z.clock.se,ne,z.clock.me⟩
  refine ⟨p,A,B₀,C,?_,x,u,v⟩
  exact z.jet p (by rw [mul_div_cancel_left₀ _ ne];exact z.clock.de)
    (by rw [div_self ne];exact Reduces.one O) x u v

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
