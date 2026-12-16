import Nonzero61
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

def Tail61 {F : Type} [Field F] (z w r v t : F) : Prop :=
  720*r^4*w^2 - 3040*r^3*w^2*z + 184*r^2*v^2*w^2 + 7968*r^2*w^2*z^2 - 48*r*t*v*w - 504*r*v^2*w^2*z - 9120*r*w^2*z^3 -
    4*t^2 - 72*t*v*w*z + v^4*w^2 - 200*v^2*w^2*z^2 + 2960*w^2*z^4 = 0 ∧
  -2160*r^5*w^2 + 16560*r^4*w^2*z - 584*r^3*v^2*w^2 - 36096*r^3*w^2*z^2 + 544*r^2*t*v*w + 4880*r^2*v^2*w^2*z +
    46656*r^2*w^2*z^3 - 52*r*t^2 - 1928*r*t*v*w*z - 11*r*v^4*w^2 - 11312*r*v^2*w^2*z^2 - 43920*r*w^2*z^4 - 20*t^2*z +
    12*t*v^3*w + 576*t*v*w*z^2 + 73*v^4*w^2*z + 4840*v^2*w^2*z^3 + 18960*w^2*z^5 = 0 ∧
  43200*r^6*w^3 - 391680*r^5*w^3*z + 9040*r^4*v^2*w^3 + 1528896*r^4*w^3*z^2 - 11840*r^3*t*v*w^2 - 107328*r^3*v^2*w^3*z -
    2599680*r^3*w^3*z^3 + 2384*r^2*t^2*w + 65888*r^2*t*v*w^2*z - 444*r^2*v^4*w^3 + 353056*r^2*v^2*w^3*z^2 +
    2055744*r^2*w^3*z^4 - 6624*r*t^2*w*z + 176*r*t*v^3*w^2 - 125952*r*t*v*w^2*z^2 + 784*r*v^4*w^3*z -
    536576*r*v^2*w^3*z^3 - 756480*r*w^3*z^5 + 68*t^2*v^2*w + 4464*t^2*w*z^2 + 1096*t*v^3*w^2*z + 76000*t*v*w^2*z^3 -
    v^6*w^3 + 4292*v^4*w^3*z^2 + 302800*v^2*w^3*z^4 + 120000*w^3*z^6 = 0

theorem four_iff61 {F : Type} [Field F] (z w r v t : F) :
    FourRows z w r v t ↔ G61 z w r v t ∧ Tail61 z w r v t := Iff.rfl
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def General61 : Prop :=
  ∃ O : ValuationSubring K, GeneralCenter h O ∧
    ∀ (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
      let z := residue O c.e
      let R := residue O c.U
      let v := residue O c.V
      let t := residue O d.T
      d.w = 1 ∧ R ≠ 0 ∧ G61 z 1 R v t ∧
      ∃ i a b : ResidueField O,
        Reduces O (seed58 h c 3 (k h)) i ∧ Reduces O (seed58 h c 3 (j h)) t ∧
        Reduces O (seed58 h c 4 (k h)) a ∧ Reduces O (seed58 h c 4 (j h)) b ∧
        FirstRow z 1 R v i ∧ SecondRow z 1 R v i t 1 a ∧ Angular61 z 1 R v i t b ∧
        (Tail61 z 1 R v t → Candidates z R v t i)

theorem general_four61 (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (four : Algebra.trdeg ℂ (intrinsic h) = 4) : General61 h := by
  obtain ⟨O,cen⟩ := measured_general h r f rows mf four.ge
  letI : CharZero (ResidueField O) := cen.base.characteristic
  let p : FirstCenter h O := ⟨cen.base,cen.nonzero,cen.curv,cen.shear,cen.small,cen.rate⟩
  refine ⟨O,cen,?_⟩
  intro c d
  obtain ⟨ew,gg,i,a,b,hi,ha,hb,fi,se,ang⟩ := field_general h r p c d rows
  have t := (first_rates h p c d).2.2.2
  rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one] at t
  refine ⟨ew,nonzero_general h r p c rows,gg,i,a,b,hi,t,ha,hb,fi,se,ang,?_⟩
  intro tail
  have all := (four_iff61 _ _ _ _ _).mpr ⟨gg,tail⟩
  have u : residue O d.w = 1 := by rw [ew,map_one]
  rw [← u] at all fi
  exact (general_case h c d fi all).2

end QSR.Integration.Ord.AxisField.Fast
