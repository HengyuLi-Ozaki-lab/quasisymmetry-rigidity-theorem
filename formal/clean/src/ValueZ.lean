import RatesZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


variable {w x y d f : ResidueField O}

theorem num (O : ValuationSubring K) (n : ℕ) : Reduces O (n:K) n :=
  ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩

def constant (h : Ready u m) (co : ConstantsIn O) :=
  putConstant co ((m.a:ℂ)*(m.b:ℂ))

theorem cp (h : Ready u m) (co : ConstantsIn O) : Reduces O (q68 h) (constant h co) := by
  have z := co.specialize ((m.a:ℂ)*(m.b:ℂ))
  rw [map_mul] at z
  exact z

theorem superValue (r : Remaining) (rows : FieldRows h r)
    {s t : K} (g : Box O s t 2 (symbolW0q h r)) (eq : s^2*t*torque h=1)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x)
    (ry : Reduces O (speed h) y) (rf : Reduces O (δ (speed h)) f) :
    let c := constant h g.co
    4*w*x-4*w^2+2*c+8*(f+y^2)+(20*w-16*x)*y+8*y^2=0 ∧
    26*w*y-(10*w^2+2*c)=0 := by
  obtain ⟨u,v⟩ := up r rows g eq
  have rc := cp h g.co
  have a := ((((num O 4).mul rw).mul rx).sub ((num O 4).mul (rw.pow 2))).add ((num O 2).mul rc)
  have b := (a.add ((num O 8).mul (rf.add (ry.pow 2)))).add
    ((((num O 20).mul rw).sub ((num O 16).mul rx)).mul ry)
  have p := b.add ((num O 8).mul (ry.pow 2))
  have q := (((num O 26).mul rw).mul ry).sub (((num O 10).mul (rw.pow 2)).add ((num O 2).mul rc))
  simp only [Nat.cast_ofNat] at p q
  exact ⟨p.unique u,q.unique v⟩

theorem slowValue (r : Remaining) (rows : FieldRows h r)
    {s t : K} (g : Box O s t 0 (symbolW0q h r)) (sk : s*t*k h=1) (eq : t*torque h=1)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) (rd : Reduces O (δ (X h)) d)
    (ry : Reduces O (speed h) y) (rf : Reduces O (δ (speed h)) f) :
    let c := constant h g.co
    Reduces O (label h r) 0 ∧ f=(2*x-w)*y+(6*w^2-12*w*x+2*c+2*d+8*x^2)-y^2 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨u,v⟩ := down r rows g sk eq
  have rc := cp h g.co
  have a := (((num O 6).mul (rw.pow 2)).sub (((num O 12).mul rw).mul rx)).add ((num O 2).mul rc)
  have b := ((a.add ((num O 2).mul rd)).add ((num O 8).mul (rx.pow 2))).add
    ((((num O 2).mul rx).sub rw).mul ry)
  have p := b.sub (rf.add (ry.pow 2))
  simp only [Nat.cast_ofNat] at p
  have z := p.unique v
  refine ⟨u,?_⟩
  linear_combination -z


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
