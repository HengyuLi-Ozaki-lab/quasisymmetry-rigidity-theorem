import Step63
import Zero63
import Level63_2
import Eliminate63
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem measured_ddb (rows : FieldRows h r)
    {i t a b : ResidueField O}
    (g : Jets62 h r c (residue O c.V) t i a b)
    (kn : KnownSix h c)
    (fi : FirstRow (residue O c.e) 1 (residue O c.U) (residue O c.V) i)
    (se : SecondRow (residue O c.e) 1 (residue O c.U) (residue O c.V) i t 1 a)
    (ang : Angular61 (residue O c.e) 1 (residue O c.U) (residue O c.V) i t b) :
    KnownSeven h c ∧ DDB62 (residue O c.e) 1 (residue O c.U) (residue O c.V) t := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨X,Y,hx,hy,x,y⟩ := step5_general h r p c rows g
  obtain ⟨Z,W,hz,hw,u,w⟩ := step6_general h r p c rows g hx hy
  obtain ⟨U,L,hu,hl,q,_⟩ := seventh_rates h r p c rows g kn hx hy hz hw
  have kn7 := seven_of_rates h c kn hu hl
  have lev := level63_2 h r p c g.k3 g.j3 g.k4 g.j4 hx hy hz hw hu hl
  have eq := lev.unique (ddb_head h r p c rows kn7)
  have nz : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact ⟨kn7,eliminate63 nz fi se ang x y u w q eq⟩

def At63 : Prop :=
  let z := residue O c.e
  let R := residue O c.U
  let v := residue O c.V
  let t := residue O d.T
  d.w = 1 ∧ R ≠ 0 ∧ KnownSeven h c ∧ FourRows z 1 R v t ∧
  ∃ i a b : ResidueField O,
    Jets62 h r c v t i a b ∧
    FirstRow z 1 R v i ∧ SecondRow z 1 R v i t 1 a ∧ Angular61 z 1 R v i t b ∧
    Candidates z R v t i

include p in
theorem measured_at63 (rows : FieldRows h r) : At63 h r c d := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨ew,nz,kn,gg,b0,b1,i,a,b,g,fi,se,ang,_⟩ := measured_at62 h r p c d rows
  obtain ⟨kn7,b2⟩ := measured_ddb h r p c rows g kn fi se ang
  have all := (four_iff62 _ _ _ _ _).mpr ⟨gg,b0,b1,b2⟩
  refine ⟨ew,nz,kn7,all,i,a,b,g,fi,se,ang,?_⟩
  have uw : residue O d.w = 1 := by rw [ew,map_one]
  rw [← uw] at all fi
  exact (general_case h c d fi all).2

end QSR.Integration.Ord.AxisField.Fast
