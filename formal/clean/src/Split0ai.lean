import Algebra0ai
import Safe0ai
import Balance0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t

theorem lower_factor {F : Type} [Field F] [CharZero F]
    {a b l w p q r ξ d v D i : F}
    (rows : constraints1 (grid a b l w p q r ξ 0 1 d v 1 D i)) :
    constraints0 (grid a b l w p q r ξ 0 1 d v 1 D i) := by
  obtain ⟨h1,h2,h3⟩ := rows
  refine ⟨?_,?_,?_⟩
  · rw [atA0];rw [atA1] at h1;linear_combination h1
  · rw [atB0];rw [atB1] at h2;linear_combination h2
  · rw [atC0];rw [atC1] at h3;linear_combination h3

theorem Strip.constraintsA (r : Remaining) (rows : FieldRows h r)
    (g : Strip h O e i z 0 ι ξ T J d v C D) (tz : Reduces O z 0) :
    constraints0 (values g r) := by
  have van : (0:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0 := by intro h;contradiction
  exact ⟨sourceA0 r rows g tz van,sourceB0 r rows g tz van,sourceC0 r rows g tz van⟩

theorem Strip.constraintsB (r : Remaining) (rows : FieldRows h r)
    (g : Strip h O e i z 1 ι ξ T J d v C D) (tz : Reduces O z 0)
    (van : m.lam=0 ∧ r.p₂ 1=0) :
    constraints1 (values g r) := by
  exact ⟨sourceA1 r rows g tz (fun _ => van),sourceB1 r rows g tz (fun _ => van),
    sourceC1 r rows g tz (fun _ => van)⟩

theorem Locus.quiet {m₀ : ℕ} {g : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (f : Locus h O e i ι ξ 1 d 0)
    (spec : d=1 ∨ ξ=0) (nz : -ξ+2*label f.co m.a*ι≠0) :
    ShearGd.Z h i∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  apply f.safe gen rank
  by_contra bad
  obtain ⟨D,dq,hi⟩ := f.high (n:=0) (by rwa [pow_zero,div_one])
  obtain ⟨u,hu,eq⟩ := f.strict_pole gen rank f.mq bad dq
  have n1 : ((u+1:ℚ):ResidueField O) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have n2 : ((u+2:ℚ):ResidueField O) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  push_cast at n1 n2
  subst D
  have p := hi.constraintsA r rows (f.faint (.inl rfl))
  unfold values at p
  exact high_quiet f.na f.ni spec nz (Rat.cast_ne_zero.mpr hu.ne') n1 n2 p

theorem Locus.fast (r : Remaining) (rows : FieldRows h r)
    (f : Locus h O e i ι ξ 1 d 1) (spec : d=1 ∨ ξ=0)
    (nz : ξ+2*label f.co m.a*ι≠0) : False := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have low := f.faint (.inr rfl)
  have iq : Q h i∈O := by
    by_contra bad
    obtain ⟨D,dq,hi⟩ := f.high (n:=0) (by rwa [pow_zero,div_one])
    have p := hi.constraintsA r rows low
    unfold values at p
    exact high_fast f.na f.sqi spec nz p
  obtain ⟨c,hc⟩ : ∃ c, Reduces O (Q h i) c := ⟨_,Reduces.self (⟨_,iq⟩:O)⟩
  have small : Reduces O (e^2) 0 := by simpa only [zero_pow (by decide : 2≠0)] using f.te.pow 2
  have p := (f.static0 hc).constraintsA r rows (by rwa [mul_one])
  unfold values at p
  obtain ⟨_,eq⟩ := stationary0 f.na f.sqi spec nz p
  have van : m.lam=0 ∧ r.p₂ 1=0 := f.real_pair eq
  have jq : Q h i/e∈O := by
    by_contra bad
    obtain ⟨D,dq,hi⟩ := f.high (n:=1) (by rwa [pow_one])
    have p := hi.constraintsB r rows low van
    unfold values at p
    exact high_fast f.na f.sqi spec nz (lower_factor p)
  obtain ⟨c,hc⟩ : ∃ c, Reduces O (Q h i/e) c := ⟨_,Reduces.self (⟨_,jq⟩:O)⟩
  have f1 := (f.static1 hc).constraintsB r rows (smulW1f small (as_member f.te)) van
  unfold values at f1
  exact stationary1 f.na f.sqi spec nz f1

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
