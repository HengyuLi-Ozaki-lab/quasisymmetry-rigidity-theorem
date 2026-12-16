import SmallGa
import TraceGa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TraceGa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

theorem small_end {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : Reduces O (k h) 0) :
    Reduces O (traceTerm h) 0 ∧ NonpositiveEnd h O := by
  obtain ⟨b,_,hh,ft,hs⟩ := finite_trace gen rank r rows co out ik
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at hh hs
  refine ⟨hh,ft,0,le_rfl,?_⟩
  rw [Complex.ofReal_zero,map_zero,sub_zero]
  exact hs


theorem strong_sign (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (e : StrongEnd h O) : NegativeEnd h O := by
  obtain ⟨_,ep,lim⟩ := physical_end r rows ends co e.1 e.2.1 e.2.2
  refine ⟨lim,-(m.a*m.b),neg_neg_of_pos m.laws.elliptic,?_⟩
  rw [Complex.ofReal_neg,Complex.ofReal_mul]
  exact shift_end co ep

theorem nonpositive (e : NegativeEnd h O) : NonpositiveEnd h O := by
  obtain ⟨lim,c,lt,sm⟩ := e
  exact ⟨lim,c,lt.le,sm⟩

def Static (h : Ready u m) (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (c : ℂ),
    Reduces O (mass h - algebraMap ℂ K c) 0 ∧ δ (mass h)/(mass h-algebraMap ℂ K c)∈O ∧
    (∀ z∈intrinsic h, δ z/z∈O) ∧ (∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0) ∧
    Shape h r O co (putConstant co c)

def AllStrong (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → StrongEnd h O

def UnitTest (h : Ready u m) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O) (κ : ResidueField O),
    mass h∉O → Reduces O (k h) κ → κ≠0 → NonpositiveEnd h O

theorem stationary (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h))
    (strong : AllStrong h) (units : UnitTest h) : Static h r := by
  obtain ⟨g,gen⟩ := generator h closed
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have pole := mass_pole r rows ends co out
  have nd : δ (mass h) ≠ 0 := by
    intro d
    obtain ⟨c,hc⟩ := (constant_iff _).mp d
    exact pole (by rw [hc];exact co c)
  have lim (P : ValuationSubring K) (pc : ConstantsIn P) (po : mass h∉P) : NonpositiveEnd h P := by
    by_cases ik : k h∈P
    · obtain ⟨κ,hk⟩ : ∃ κ, Reduces P (k h) κ := ⟨_,Reduces.self (O:=P) ⟨_,ik⟩⟩
      by_cases nz : κ=0
      · subst κ
        exact (small_end gen rank r rows pc po hk).2
      exact units P pc κ po hk nz
    exact nonpositive (strong_sign r rows ends pc (strong P pc ik))
  obtain ⟨P,pc,c,s,m,reg,still⟩ := signed_stationary_at gen rank nd co pole
    (strong_sign r rows ends co (strong O co out)) lim
  have hy := pc.shift s
  have ik : k h ∈ P := Classical.byContradiction (fun bad =>
    mass_pole r rows ends pc bad (as_member hy))
  exact ⟨P,pc,c,s,m,reg,still,shape r rows pc reg still ty hy ik⟩

end QSR.Integration.Ord.AxisField.Lower.TraceGa
