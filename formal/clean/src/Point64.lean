import Direction64
import Values64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

noncomputable def point64 {F : Type} [Field F] (q : F) : Fin 13 → F :=
  ![1,q,-1,-6*q,5,26*q,-11,-60*q,-11,-476*q,491,9576*q,0]

theorem map_point64 {F G : Type} [Field F] [Field G]
    (μ : F →+* G) (q : F) (i : Fin 13) : μ (point64 q i) = point64 (μ q) i := by
  fin_cases i <;> simp [point64,map_ofNat]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))
noncomputable def coords64 : Fin 13 → K :=
  let J := seed58 h c
  ![J 2 (k h),J 2 (j h),J 3 (k h),J 3 (j h),J 4 (k h),J 4 (j h),
    J 5 (k h),J 5 (j h),J 6 (k h),J 6 (j h),J 7 (k h),J 7 (j h),(δ (k h))⁻¹]

noncomputable def deviation64 (Q : ℂ) (i : Fin 13) : K :=
  algebraMap ℂ K (if i.val % 2 = 1 ∨ i = 12 then Q else 1) *
    (coords64 h c i - algebraMap ℂ K (point64 Q i))

include p in
theorem measured_point64 (rows : FieldRows h r) (e : residue O c.e = 1) :
    (residue O c.V)^2 = 8 ∧
      ∀ i, Reduces O (coords64 h c i) (point64 (residue O c.V) i) := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  obtain ⟨_,_,kn,_,i,a,b,g,_,se,ang,alt⟩ := measured_at63 h r p c d rows
  rcases alt with ⟨_,ur,q2,tv,ei⟩|alt
  · have six : KnownSix h c := fun n hn le => kn n hn (by omega)
    obtain ⟨X,Y,hx,hy,x,y⟩ := step5_general h r p c rows g
    obtain ⟨Z,W,hz,hw,z,w⟩ := step6_general h r p c rows g hx hy
    obtain ⟨U,L,hu,hl,u7,l7⟩ := seventh_rates h r p c rows g six hx hy hz hw
    rw [e,ur,tv,ei] at se ang x y z w u7 l7
    obtain ⟨ea,ej,ex,ey,ez,ew,eu,el⟩ := constants64 q2 se ang x y z w u7 l7
    have hk2 := g.k2
    have hk3 := g.k3
    have hj3 := g.j3
    have hk4 := g.k4
    have hj4 := g.j4
    rw [ur] at hk2
    rw [ei] at hk3
    rw [tv] at hj3
    rw [ea] at hk4
    rw [ej] at hj4
    rw [ex] at hx
    rw [ey] at hy
    rw [ez] at hz
    rw [ew] at hw
    rw [eu] at hu
    rw [el] at hl
    refine ⟨q2,?_⟩
    intro n
    fin_cases n
    · exact hk2
    · exact g.j2
    · exact hk3
    · exact hj3
    · exact hk4
    · exact hj4
    · exact hx
    · exact hy
    · exact hz
    · exact hw
    · exact hu
    · exact hl
    · exact p.small
  · exact (zero_ne_one (alt.1.symm.trans e)).elim

end QSR.Integration.Ord.AxisField.Fast
