import Elements1H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

noncomputable def row1 {E : Type} [_root_.Field E] (c z a b d : E) :=
  12*(-c^2+6*c*z+3*z^2)*a+z*(3*c+2*z)*b+2*z*(z+c)*d
noncomputable def row2 {E : Type} [_root_.Field E] (c z a b : E) :=
  192*c^2*z*a+3*c^2*z*b
noncomputable def row3 {E : Type} [_root_.Field E] (c z a : E) := 192*c^3*z*a

structure Stage (h : Ready u m) (O : ValuationSubring K) (η c z a b d e : K)
    (C Z H L R S : ResidueField O) : Prop where
  coeff : Lift h O η c 0 C 0
  clock : ∃ j, Lift h O η z (2*z*(z+c)) Z j
  first : Lift h O η a (2*c*a) 0 0
  second : Lift h O η b (c*b) 0 (-(Z*H)*L)
  third : Lift h O η d 0 0 (-(Z*H)*R)
  last : Lift h O η e 0 0 (-(Z*H)*S)

variable {η c z a b d e : K}
variable {C Z H L R S : ResidueField O}

theorem Stage.step0 (co : ConstantsIn O) (q : Stage h O η c z a b d e C Z H L R S) :
    Lift h O η (row0 c z a b d e) ((row1 c z a b d)+(0)*(row0 c z a b d e)) 0 (-(Z*H)*(Z*L+Z*R+S)) := by
  obtain ⟨j,pz⟩ := q.clock
  have pc := q.coeff
  have pa := q.first
  have pb := q.second
  have pd := q.third
  have pe := q.last
  unfold row0 row1
  convert (((((((Lift.lit h co η 18).mul pz).sub ((Lift.lit h co η 6).mul pc)).mul pa).add (pz.mul pb)).add (pz.mul pd)).add pe) using 1 <;> ring

theorem Stage.step1 (co : ConstantsIn O) (q : Stage h O η c z a b d e C Z H L R S) :
    Lift h O η (row1 c z a b d) ((row2 c z a b)+(2*c+4*z)*(row1 c z a b d)) 0 (-(Z*H)*(Z*(3*C+2*Z)*L+2*Z*(Z+C)*R)) := by
  obtain ⟨j,pz⟩ := q.clock
  have pc := q.coeff
  have pa := q.first
  have pb := q.second
  have pd := q.third
  unfold row1 row2
  convert (((((Lift.lit h co η 12).mul ((((pc.sq).neg).add (((Lift.lit h co η 6).mul pc).mul pz)).add ((Lift.lit h co η 3).mul (pz.sq)))).mul pa).add ((pz.mul (((Lift.lit h co η 3).mul pc).add ((Lift.lit h co η 2).mul pz))).mul pb)).add ((((Lift.lit h co η 2).mul pz).mul (pz.add pc)).mul pd)) using 1 <;> ring

theorem Stage.step2 (co : ConstantsIn O) (q : Stage h O η c z a b d e C Z H L R S) :
    Lift h O η (row2 c z a b) ((row3 c z a)+(3*c+2*z)*(row2 c z a b)) 0 (-(Z*H)*(3*C^2*Z*L)) := by
  obtain ⟨j,pz⟩ := q.clock
  have pc := q.coeff
  have pa := q.first
  have pb := q.second
  unfold row2 row3
  convert (((((Lift.lit h co η 192).mul (pc.sq)).mul pz).mul pa).add ((((Lift.lit h co η 3).mul (pc.sq)).mul pz).mul pb)) using 1 <;> ring

theorem Stage.step3 (co : ConstantsIn O) (q : Stage h O η c z a b d e C Z H L R S) :
    Lift h O η (row3 c z a) ((0)+(4*c+2*z)*(row3 c z a)) 0 (0) := by
  obtain ⟨j,pz⟩ := q.clock
  have pc := q.coeff
  have pa := q.first
  unfold row3
  convert (((((Lift.lit h co η 192).mul (pc.sq)).mul pc).mul pz).mul pa) using 1 <;> ring


theorem Lift.shift {x y v : K} {p r w f f' : ResidueField O}
    (g : LogW1e h O η) (rate : Reduces O (2*η*X h) (-(2*Z)))
    (step : Lift h O η x (y+v*x) p r) (pv : Reduces O v w)
    (s : Reduces O (k h^2*x) f) (ds : Pair74 h O η 1 f f') :
    Reduces O (k h^2*y) (f'+(2*Z-w)*f-r) := by
  convert (step.transport g s ds rate).sub (pv.mul s) using 1 <;> ring

theorem Stage.shiftAll {f0 f1 f2 f3 f4 b0 b1 b2 b3 : ResidueField O}
    (co : ConstantsIn O) (q : Stage h O η c z a b d e C Z H L R S)
    (g : LogW1e h O η) (rate : Reduces O (2*η*X h) (-(2*Z)))
    (s : Reduces O (k h^2*row0 c z a b d e) f0)
    (p0 : Pair74 h O η 1 f0 b0) (p1 : Pair74 h O η 1 f1 b1)
    (p2 : Pair74 h O η 1 f2 b2) (p3 : Pair74 h O η 1 f3 b3)
    (e1 : b0+(2*Z-0)*f0-(-(Z*H)*(Z*L+Z*R+S))=f1)
    (e2 : b1+(2*Z-(2*C+4*Z))*f1-(-(Z*H)*(Z*(3*C+2*Z)*L+2*Z*(Z+C)*R))=f2)
    (e3 : b2+(2*Z-(3*C+2*Z))*f2-(-(Z*H)*(3*C^2*Z*L))=f3)
    (e4 : b3+(2*Z-(4*C+2*Z))*f3-0=f4) :
    f4=0 := by
  obtain ⟨_,pz⟩ := q.clock
  have c' := q.coeff.ref
  have z' := pz.ref
  have v1 := ((num O 2).mul c').add ((num O 4).mul z')
  have v2 := ((num O 3).mul c').add ((num O 2).mul z')
  have v3 := ((num O 4).mul c').add ((num O 2).mul z')
  simp only [Nat.cast_ofNat] at v1 v2 v3
  have a1 := (q.step0 co).shift g rate (Reduces.zero O) s p0
  rw [e1] at a1
  have a2 := (q.step1 co).shift g rate v1 a1 p1
  rw [e2] at a2
  have a3 := (q.step2 co).shift g rate v2 a2 p2
  rw [e3] at a3
  have a4 := (q.step3 co).shift g rate v3 a3 p3
  rw [e4,mul_zero] at a4
  exact a4.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
