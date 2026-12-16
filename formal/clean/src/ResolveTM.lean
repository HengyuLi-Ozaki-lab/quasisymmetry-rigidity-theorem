import TightTM
import CenteredTM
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

noncomputable def stock (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining)
    (χ : ℂ) (t : ResidueField O) (i : ℕ) : ResidueField O :=
  if i≤14 then putConstant co (CommonTF.coeff m r (i+2)) else
  if i=15 then putConstant co χ else t

theorem focus_map (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining)
    (χ : ℂ) (t : ResidueField O) :
    surface co m r χ 0 t = fun i => (focusSrc i).read (stock co m r χ t) := by
  funext i
  let a := putConstant co (m.a:ℂ)
  let b := putConstant co (m.b:ℂ)
  by_cases q : i≤28
  · interval_cases i
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm

    · change putConstant co χ*(0+a*b)=a*(b*putConstant co χ)
      ring
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm

    · change ((2-((1:ℕ):ResidueField O))*0-((1:ℕ):ResidueField O)*(-1)*(a*b))=a*b
      norm_num <;> ring

    · change ((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*0-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))=(-((2:ℕ):ResidueField O))*(a*b)
      norm_num <;> ring

    · change ((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*0-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))=((8:ℕ):ResidueField O)*(a*b)
      norm_num <;> ring

    · change ((2-((4:ℕ):ResidueField O))*((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*0-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))))*(a*b))=(-((40:ℕ):ResidueField O))*(a*b)
      norm_num <;> ring

    · change ((2-((5:ℕ):ResidueField O))*((2-((4:ℕ):ResidueField O))*((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*0-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))))*(a*b))-((5:ℕ):ResidueField O)*(-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))))*(a*b))=((240:ℕ):ResidueField O)*(a*b)
      norm_num <;> ring
    · rfl
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm

  have k : i-24≠0 := by omega
  have l : focusSrc i=(.lit 0) := by
    unfold focusSrc
    rw [if_neg (show i≠0 by omega),
      if_neg (show i≠1 by omega),
      if_neg (show i≠2 by omega),
      if_neg (show i≠3 by omega),
      if_neg (show i≠4 by omega),
      if_neg (show i≠5 by omega),
      if_neg (show i≠6 by omega),
      if_neg (show i≠7 by omega),
      if_neg (show i≠8 by omega),
      if_neg (show i≠9 by omega),
      if_neg (show i≠10 by omega),
      if_neg (show i≠11 by omega),
      if_neg (show i≠12 by omega),
      if_neg (show i≠13 by omega),
      if_neg (show i≠14 by omega),
      if_neg (show i≠15 by omega),
      if_neg (show i≠16 by omega),
      if_neg (show i≠17 by omega),
      if_neg (show i≠18 by omega),
      if_neg (show i≠19 by omega),
      if_neg (show i≠20 by omega),
      if_neg (show i≠21 by omega),
      if_neg (show i≠22 by omega),
      if_neg (show i≠23 by omega),
      if_neg (show i≠24 by omega),
      if_neg (show i≠25 by omega),
      if_neg (show i≠26 by omega),
      if_neg (show i≠27 by omega),
      if_neg (show i≠28 by omega)]
  rw [l]
  unfold surface
  dsimp only
  split_ifs <;> try omega
  rw [hold,if_neg k]
  exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm

theorem Site.center_raw (s : Site h r O χ) (rows : FieldRows h r) (z : gamma m r χ=0) :
    let φ := putConstant s.co
    let a := φ (m.a:ℂ)
    let b := φ (m.b:ℂ)
    let t := φ (beta m r χ:ℂ)
    valGate a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) t 0 0 0=0 ∧
    valBand (φ χ*(0+a*b)) a b (φ (m.lam:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ χ) 0 (0+a*b) (-2*(a*b)) t 0 0=0 ∧
    valFocus a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 0:ℂ)) (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 0:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) t=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  obtain ⟨rt,rx,_⟩ := s.base rows
  rw [z,Complex.ofReal_zero,map_zero] at rx
  have pr := s.eqs rows rx rt
  have v := (read_expr eqLast (s.surf rows rx rt)).unique (s.last rows)
  rw [focus_map,expr_equal68 _ _ _ _ focusCheck,expandFocus] at v
  exact ⟨pr.1,pr.2,v⟩

def Cost (a b l t : ℝ) (χ : ℂ) : Prop :=
  (χ= -9 ∧ 396*a*b-53*t^2+104*t*l=0) ∨
  (χ=583/5 ∧ 152456*a*b-217985*t^2+101510*t*l=0)

theorem Site.cost (s : Site h r O χ) (rows : FieldRows h r) (z : gamma m r χ=0) :
    Cost m.a m.b m.lam (beta m r χ) χ := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := (putConstant s.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  obtain ⟨g,v,f⟩ := s.center_raw rows z
  have na := (map_ne_zero φ).mpr m.a_ne
  rcases s.lab with ⟨x,c⟩|⟨x,c⟩
  · refine Or.inl ⟨x,?_⟩
    have d : φ (Bound0y.tag m r)=52/9 := by
      change putConstant s.co (Bound0y.tag m r:ℂ)=_
      rw [c,map_div₀,map_ofNat,map_ofNat]
    rw [d] at profile
    have e : putConstant s.co χ= -9 := by
      exact (congrArg (putConstant s.co) x).trans (by rw [map_neg,map_ofNat])
    rw [e] at g v f
    apply φ.injective
    simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,map_zero]
    exact centered0 na profile g v f
  refine Or.inr ⟨x,?_⟩
  have d : φ (Bound0y.tag m r)= -7796/583 := by
    change putConstant s.co (Bound0y.tag m r:ℂ)=_
    rw [c,map_div₀,map_neg,map_ofNat,map_ofNat]
  rw [d] at profile
  have e : putConstant s.co χ=583/5 := by
    exact (congrArg (putConstant s.co) x).trans (by rw [map_div₀,map_ofNat,map_ofNat])
  rw [e] at g v f
  apply φ.injective
  simp only [map_mul,map_pow,map_sub,map_add,map_ofNat,map_zero]
  exact centered1 na profile g v f

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
