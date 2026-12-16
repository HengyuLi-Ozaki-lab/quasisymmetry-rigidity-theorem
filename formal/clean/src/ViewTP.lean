import ResolveTM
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
namespace CommonTP
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}
open CommonTM

noncomputable def viewSrc (i : ℕ) : Expr68 :=
    if i=0 then (.lit 0) else
    if i=1 then (.mul (.atom 15) (.add (.atom 17) (.mul (.atom 0) (.atom 1)))) else
    if i=2 then (.atom 0) else
    if i=3 then (.atom 1) else
    if i=4 then (.atom 2) else
    if i=5 then (.atom 3) else
    if i=6 then (.atom 4) else
    if i=7 then (.atom 5) else
    if i=8 then (.atom 6) else
    if i=9 then (.atom 7) else
    if i=10 then (.atom 8) else
    if i=11 then (.atom 9) else
    if i=12 then (.atom 10) else
    if i=13 then (.atom 11) else
    if i=14 then (.atom 12) else
    if i=15 then (.atom 13) else
    if i=16 then (.atom 14) else
    if i=17 then (.atom 15) else
    if i=18 then (.atom 17) else
    if i=19 then (.add (.atom 17) (.mul (.atom 0) (.atom 1))) else
    if i=20 then (.mul (.neg (.lit 2)) (.mul (.atom 0) (.atom 1))) else
    if i=21 then (.mul (.lit 8) (.mul (.atom 0) (.atom 1))) else
    if i=22 then (.mul (.neg (.lit 40)) (.mul (.atom 0) (.atom 1))) else
    if i=23 then (.mul (.lit 240) (.mul (.atom 0) (.atom 1))) else
    if i=24 then (.atom 16) else
    if i=25 then (.lit 0) else
    if i=26 then (.lit 0) else
    if i=27 then (.lit 0) else
    if i=28 then (.lit 0) else (.lit 0)
noncomputable def stockTP (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining)
    (χ : ℂ) (t z : ResidueField O) (i : ℕ) : ResidueField O :=
  if i≤14 then putConstant co (CommonTF.coeff m r (i+2)) else
  if i=15 then putConstant co χ else if i=16 then t else z

theorem view_map (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining)
    (χ : ℂ) (t z : ResidueField O) :
    surface co m r χ z t = fun i => (viewSrc i).read (stockTP co m r χ t z) := by
  funext i
  let a := putConstant co (m.a:ℂ)
  let b := putConstant co (m.b:ℂ)
  by_cases q : i≤28
  · interval_cases i
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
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
    · rfl
    · rfl

    · change ((2-((1:ℕ):ResidueField O))*z-((1:ℕ):ResidueField O)*(-1)*(a*b))=z+a*b
      norm_num <;> ring

    · change ((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*z-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))=(-((2:ℕ):ResidueField O))*(a*b)
      norm_num <;> ring

    · change ((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*z-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))=((8:ℕ):ResidueField O)*(a*b)
      norm_num <;> ring

    · change ((2-((4:ℕ):ResidueField O))*((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*z-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))))*(a*b))=(-((40:ℕ):ResidueField O))*(a*b)
      norm_num <;> ring

    · change ((2-((5:ℕ):ResidueField O))*((2-((4:ℕ):ResidueField O))*((2-((3:ℕ):ResidueField O))*((2-((2:ℕ):ResidueField O))*((2-((1:ℕ):ResidueField O))*z-((1:ℕ):ResidueField O)*(-1)*(a*b))-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))*(a*b))-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))*(a*b))-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1))))*(a*b))-((5:ℕ):ResidueField O)*(-((4:ℕ):ResidueField O)*(-((3:ℕ):ResidueField O)*(-((2:ℕ):ResidueField O)*(-((1:ℕ):ResidueField O)*(-1)))))*(a*b))=((240:ℕ):ResidueField O)*(a*b)
      norm_num <;> ring
    · rfl
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
    · exact (show ((0:ℕ):ResidueField O)=0 from Nat.cast_zero).symm
  have k : i-24≠0 := by omega
  have l : viewSrc i=(.lit 0) := by
    unfold viewSrc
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


end CommonTP
end QSR.Integration.Ord.AxisField.Lower
