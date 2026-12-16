import Leading56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable (f : Fiber δ (k h) (j h))

theorem measured_pair (rows : FieldRows h r) (mf : MeasuredFiber h f)
    {O : ValuationSubring K} (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h))
    {I : ResidueField O} (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I) :
    ∃ A B' : ResidueField O,
      Reduces O (scaledJet h c.e d.w 4 (k h)) A ∧
      Reduces O (scaledJet h c.e d.w 4 (j h)) B' ∧
      (-72*I*residue O c.e + 8*A + 6*residue O d.T*residue O c.V +
        20*residue O d.w*(residue O c.V)^2*residue O c.e -
        160*residue O d.w*(residue O c.e)^3 = 0) ∧
      -2*I*residue O c.V + 2*B' + 14*residue O d.T*residue O c.e +
        12*residue O d.w*residue O c.V*(residue O c.e)^2 = 0 := by
  have pc : FirstCenter h O :=
    ⟨p.base,p.nonzero,p.curv,p.shear,p.small,p.rate⟩
  have bound := y_error h r pc c d rows hi
  rw [measured_fast_zero h r f mf p c,mul_zero,add_zero] at bound
  exact fast_pair h r c d f rows mf p hi bound

def MissingSix : Prop :=
  ∃ (O : ValuationSubring K) (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h))
    (i3 i4 j4 : ResidueField O),
    let J := scaledJet h c.e d.w
    let μ := putConstant p.base
    let z := residue O c.e
    let w := residue O d.w
    let v := residue O c.V
    let t := residue O d.T
    residue O c.U = 0 ∧ Reduces O (J 3 (k h)) i3 ∧
    8*i3+2*w*v^2+40*w*z^2=0 ∧
    Reduces O (J 4 (k h)) i4 ∧ Reduces O (J 4 (j h)) j4 ∧
    -72*i3*z + 8*i4 + 6*t*v + 20*w*v^2*z - 160*w*z^3 = 0 ∧
    -2*i3*v + 2*j4 + 14*t*z + 12*w*v*z^2 = 0 ∧
    ¬ ∃ i5 j5 i6 : ResidueField O,
        Reduces O (J 5 (k h)) i5 ∧ Reduces O (J 5 (j h)) j5 ∧ Reduces O (J 6 (k h)) i6 ∧
        Six z w v t (μ ((m.b:ℂ)/m.a)) (μ ((m.lam:ℂ)/m.a)) i3 i4 j4 i5 j5 i6

theorem missing_six (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) : MissingSix h f := by
  obtain ⟨O,p,c,d,i3,z,hi,eq,bad⟩ := high_obstruction h r f rows mf high
  obtain ⟨i4,j4,a,b,dp,ang⟩ := measured_pair h r f rows mf p c d hi
  refine ⟨O,p,c,d,i3,i4,j4,z,hi,eq,a,b,dp,ang,?_⟩
  rintro ⟨i5,j5,i6,g,y,l,hy⟩
  exact bad ⟨i4,j4,i5,j5,i6,a,b,g,y,l,dp,ang,hy⟩


end QSR.Integration.Ord.AxisField.Fast
