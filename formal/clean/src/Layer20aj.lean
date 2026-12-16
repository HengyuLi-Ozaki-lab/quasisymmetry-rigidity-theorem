import Inputs0aj
import Solve20aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0s EndW0r Time0t
variable {β : ℚ} {l : ℕ} {C T α : ResidueField O}
theorem sample_at_exception {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) (ik : Reduces O (k h) 0)
    (bad : Z₀ h∉O) : ∃ s i ι β, Sample h O s i ι β := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨f,y,g,nf,_,ey⟩ := (finite_zero gen rank r rows co ik).resolve_left bad
  obtain ⟨i,ι,rot,ri,eq⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
  obtain ⟨e,k⟩ := unit_clock g nf rot ri (v:=0) (by rwa [zero_mul])
  have tag0 : -f=2*ι*label g.co m.a := by linear_combination -2*eq+2*ey
  have out : ShearGd.Z h i∉O := fun mz => bad (rot.regular g.co (as_member g.my) mz (as_member ri))
  obtain ⟨β,hβ⟩ := sample_of_locus gen rank k tag0 out
  exact ⟨-e,i,ι,β,hβ⟩

theorem Sample.na (g : Sample h O s i ι β) : label g.co m.a≠0 :=
  (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)

theorem Sample.ni (g : Sample h O s i ι β) : ι≠0 := by
  intro z
  have e := g.sqi
  rw [z] at e
  norm_num at e

theorem Sample.two (g : Sample h O s i ι β) (r : Remaining) (rows : FieldRows h r) :
    m.lam=0 ∧ r.p₂ 1=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have van : 2=3 → m.lam=0 ∧ r.p₂ 1=0 := by intro x;contradiction
  have good : s*P h i /s^2 ∈ O := by
    by_contra bad
    obtain ⟨α,u⟩ := g.high bad
    have t := u.table r van
    have x := observeA2 r rows g.toRotation t g.ri
    have y := observeB2 r rows g.toRotation t g.ri
    unfold Level.data at x y
    rw [peakA2] at x
    rw [peakB2] at y
    exact high_test g.lo g.hi g.na g.ni x y
  obtain ⟨C,u⟩ := g.rest (by decide) good
  have t := u.table r van
  have x := observeA2 r rows g.toRotation t g.ri
  have y := observeB2 r rows g.toRotation t g.ri
  change residualA2 (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
    (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
    (label g.co (r.p₂ 2)) 2 β C 1 ι)=0 at x
  rw [baseA2 _ _ _ _ _ _ _ _ _ _ g.sqi] at x
  change residualB2 (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
    (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
    (label g.co (r.p₂ 2)) 2 β C 1 ι)=0 at y
  rw [baseB2] at y
  have z := low_two g.lo g.hi g.na g.ni x y
  have c : label g.co m.lam^2-6*ι*label g.co (-(r.p₂ 1))=0 := by
    rw [show label g.co (-(r.p₂ 1))= -label g.co (r.p₂ 1) by
      rw [Fiber0ah.label,Complex.ofReal_neg,map_neg];rfl,mul_neg,sub_neg_eq_add]
    exact z
  obtain ⟨hv,hq⟩ := g.real_pair c
  exact ⟨hv,neg_eq_zero.mp hq⟩

end QSR.Integration.Ord.AxisField.Lower.Double0aj
