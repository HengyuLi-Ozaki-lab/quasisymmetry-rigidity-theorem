import Pivot49

/-! The remaining eight polynomial equations, checked by definitional
equality against CenterSystem when adjoining the first physical row. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {F : Type} [Field F]

def Eight (z u v t x y i3 i4 j4 i5 j5 i6 : F) : Prop :=
  -72*i3*z + 8*i4 + 6*t*v + 20*u*v^2*z - 160*u*z^3 = 0 ∧
  -2*i3*v + 2*j4 + 14*t*z + 12*u*v*z^2 = 0 ∧
  24*i3^2 + 544*i3*u*z^2 - 88*i4*u*z + 8*i5 + 8*j4*u*v + 6*t^2 + 84*t*u*v*z + 104*u^2*v^2*z^2 + 800*u^2*z^4 = 0 ∧
  24*i3*u*v*z - 4*i4*u*v + 16*j4*u*z + 2*j5 + 12*t*u*z^2 - 2*u^2*v^3*z - 64*u^2*v*z^3 = 0 ∧
  -496*i3^2*z + 80*i3*i4 + 68*i3*u*v^2*z - 4288*i3*u*z^3 + 808*i4*u*z^2 - 104*i5*z + 8*i6 + 20*j4*t + 144*j4*u*v*z
    + 10*j5*v + 108*t^2*z + 564*t*u*v*z^2 + 312*u^2*v^2*z^3 - 4800*u^2*z^5 = 0 ∧
  24*i3^2 - 480*i3*u*x*z^2 - 216*i3*u*y*z^2 - 600*i3*u*z^2 + 48*i4*u*x*z + 24*i4*u*y*z + 88*i4*u*z + 6*j4*u*v +
    6*t^2 + 36*t*u*v*x*z + 18*t*u*v*y*z + 174*t*u*v*z + 108*u^2*v^2*x*z^2 + 60*u^2*v^2*y*z^2 + 436*u^2*v^2*z^2 -
    1200*u^2*x*z^4 - 480*u^2*y*z^4 - 2000*u^2*z^4 = 0 ∧
  768*i3^2*x + 288*i3^2*y + 1440*i3^2 + 48*i3*u*v^2*x - 768*i3*u*v^2 + 14016*i3*u*x*z^2 + 7392*i3*u*y*z^2 +
    29504*i3*u*z^2 - 2112*i4*u*x*z - 1152*i4*u*y*z - 4160*i4*u*z + 192*i5*x + 96*i5*y + 352*i5 + 192*j4*u*v*x +
    96*j4*u*v*y + 808*j4*u*v + 144*t^2*x + 72*t^2*y + 240*t^2 + 2016*t*u*v*x*z + 936*t*u*v*y*z + 6240*t*u*v*z -
    96*u^2*v^4 + 2496*u^2*v^2*x*z^2 + 1008*u^2*v^2*y*z^2 + 3616*u^2*v^2*z^2 + 19200*u^2*x*z^4 + 11520*u^2*y*z^4
    + 64000*u^2*z^4 = 0 ∧
  -28032*i3^2*x*z - 12576*i3^2*y*z - 37856*i3^2*z + 3840*i3*i4*x + 1632*i3*i4*y + 5600*i3*i4 + 1296*i3*t*v*x +
    504*i3*t*v*y + 24*i3*t*v + 2784*i3*u*v^2*x*z + 1200*i3*u*v^2*y*z + 10832*i3*u*v^2*z - 130176*i3*u*x*z^3 -
    79680*i3*u*y*z^3 - 377536*i3*u*z^3 + 336*i4*u*v^2*x + 144*i4*u*v^2*y - 312*i4*u*v^2 + 18240*i4*u*x*z^2 +
    12000*i4*u*y*z^2 + 54464*i4*u*z^2 - 2304*i5*x*z - 1440*i5*y*z - 5920*i5*z + 192*i6*x + 96*i6*y + 352*i6 +
    480*j4*t*x + 240*j4*t*y + 1288*j4*t + 3648*j4*u*v*x*z + 1536*j4*u*v*y*z + 9168*j4*u*v*z + 240*j5*v*x +
    120*j5*v*y + 1064*j5*v + 2736*t^2*x*z + 1152*t^2*y*z + 6480*t^2*z + 216*t*u*v^3*x + 108*t*u*v^3*y +
    492*t*u*v^3 + 15552*t*u*v*x*z^2 + 4896*t*u*v*y*z^2 + 12096*t*u*v*z^2 + 648*u^2*v^4*x*z + 360*u^2*v^4*y*z +
    2424*u^2*v^4*z + 2784*u^2*v^2*x*z^3 - 1152*u^2*v^2*y*z^3 - 15648*u^2*v^2*z^3 - 96000*u^2*x*z^5 -
    80640*u^2*y*z^5 - 576000*u^2*z^5 = 0

theorem nine_split (z u v t x y i3 i4 j4 i5 j5 i6 : F) :
    CenterSystem z u v t x y i3 i4 j4 i5 j5 i6 ↔
      (8*i3 + 2*u*v^2 + 40*u*z^2 = 0) ∧ Eight z u v t x y i3 i4 j4 i5 j5 i6 := Iff.rfl

variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def EightAt {O : ValuationSubring K} (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h))
    (i3 : ResidueField O) : Prop :=
  let J := scaledJet h c.e d.w
  let μ := putConstant p.base
  ∃ i4 j4 i5 j5 i6 : ResidueField O,
    Reduces O (J 4 (k h)) i4 ∧ Reduces O (J 4 (j h)) j4 ∧
    Reduces O (J 5 (k h)) i5 ∧ Reduces O (J 5 (j h)) j5 ∧ Reduces O (J 6 (k h)) i6 ∧
    Eight (residue O c.e) (residue O d.w) (residue O c.V) (residue O d.T)
      (μ ((m.b:ℂ)/m.a)) (μ ((m.lam:ℂ)/m.a)) i3 i4 j4 i5 j5 i6

def EightTests : Prop :=
  ∀ (O : ValuationSubring K) (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
    residue O c.U = 0 → ∀ i3 : ResidueField O,
    Reduces O (scaledJet h c.e d.w 3 (k h)) i3 →
    8*i3+2*residue O d.w*(residue O c.V)^2+40*residue O d.w*(residue O c.e)^2=0 →
    EightAt h f p c d i3

theorem center_from_eight (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tail : EightTests h f) : CenterTests h f := by
  intro O p c d z
  obtain ⟨i3,hi,eq⟩ := fast_first h r c d f rows mf p
  obtain ⟨i4,j4,i5,j5,i6,a,b,g,y,l,hy⟩ := tail O p c d z i3 hi eq
  exact ⟨i3,i4,j4,i5,j5,i6,hi,a,b,g,y,l,eq,hy⟩

theorem eight_cases (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tail : EightTests h f) :
    intrinsic h = L h 2 ∧ f.AlgebraicPair ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬ BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 3)) :=
  center_cases h r f rows mf (center_from_eight h r f rows mf tail)

theorem high_obstruction (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) :
    ∃ (O : ValuationSubring K) (p : FastCenter h f O)
      (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h))
      (i3 : ResidueField O), residue O c.U = 0 ∧
        Reduces O (scaledJet h c.e d.w 3 (k h)) i3 ∧
        8*i3+2*residue O d.w*(residue O c.V)^2+40*residue O d.w*(residue O c.e)^2=0 ∧
        ¬ EightAt h f p c d i3 := by
  obtain ⟨O,p,c,d,z,bad⟩ := measured_center_failure h r f rows mf high
  obtain ⟨i3,hi,eq⟩ := fast_first h r c d f rows mf p
  refine ⟨O,p,c,d,i3,z,hi,eq,?_⟩
  rintro ⟨i4,j4,i5,j5,i6,a,b,g,y,l,hy⟩
  exact bad ⟨i3,i4,j4,i5,j5,i6,hi,a,b,g,y,l,eq,hy⟩

end QSR.Integration.Ord.AxisField.Fast
