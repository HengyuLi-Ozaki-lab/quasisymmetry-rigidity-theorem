import Start50
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def angularA :=
  2*k h*(δ (k h)-(fr h r).a*k h*j h)*δ (δ (δ (j h))) -
  2*(k h*(δ (j h)+(fr h r).b+(fr h r).a*(j h)^2)-(fr h r).a/(k h)^3)*δ (δ (δ (k h)))

variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

include p

theorem angular_left :
    let x := 2*k h*(δ (k h)-(fr h r).a*k h*j h)
    let ε := (δ (k h))⁻¹
    Reduces O (ε*x) 2 ∧
    Reduces O (ε^2*(c.e:K)*δ x) (2*(residue O c.e + residue O c.U)) := by
  intro x ε
  have two : Reduces O 2 2 := by simpa only [one_add_one_eq_two] using ((Reduces.one O).add (Reduces.one O))
  have a : Reduces O (fr h r).a _ := p.base.specialize (m.a:ℂ)
  have da : δ (fr h r).a = 0 := δ.map_algebraMap (m.a:ℂ)
  have dt : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have dk : Reduces O (ε*δ (k h)) 1 := by
    rw [inv_mul_cancel₀ p.nonzero]
    exact Reduces.one O
  have i : Reduces O (ε^2*(c.e:K)*δ (δ (k h))) (residue O c.U) := by
    refine ⟨c.U,?_,rfl⟩
    rw [c.first]
    change (c.e:K) * (ε^2*δ (δ (k h))) = _
    ring
  have e := Reduces.self c.e
  have g := dk.sub (((p.small.mul a).mul p.curv).mul p.shear)
  have dg := i.sub ((((p.small.mul e).mul a).mul dk).mul p.shear)
  have h2 := dg.sub (((((p.small.pow 2).mul e).mul a).mul p.curv).mul p.rate)
  constructor
  · convert (two.mul p.curv).mul g using 1
    · unfold x ε; ring
    · ring
  · convert ((((two.mul e).mul dk).mul g).add ((two.mul p.curv).mul h2)) using 1
    · simp only [x,ε,map_sub,Derivation.leibniz,smul_eq_mul,dt,da]
      ring
    · ring

theorem angular_right :
    let y := 2*(k h*(δ (j h)+(fr h r).b+(fr h r).a*(j h)^2)-(fr h r).a/(k h)^3)
    let ε := (δ (k h))⁻¹
    Reduces O (ε*y) 0 ∧ Reduces O (ε^2*(c.e:K)*δ y) (2*residue O c.V) := by
  intro y ε
  have two : Reduces O 2 2 := by simpa only [one_add_one_eq_two] using ((Reduces.one O).add (Reduces.one O))
  have three : Reduces O 3 3 := by convert two.add (Reduces.one O) using 1
  have a : Reduces O (fr h r).a _ := p.base.specialize (m.a:ℂ)
  have b : Reduces O (fr h r).b _ := p.base.specialize (m.b:ℂ)
  have da : δ (fr h r).a = 0 := δ.map_algebraMap (m.a:ℂ)
  have db : δ (fr h r).b = 0 := δ.map_algebraMap (m.b:ℂ)
  have dt : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have dk : Reduces O (ε*δ (k h)) 1 := by
    rw [inv_mul_cancel₀ p.nonzero]
    exact Reduces.one O
  have i : Reduces O (ε^2*(c.e:K)*δ (δ (j h))) (residue O c.V) := by
    refine ⟨c.V,?_,rfl⟩
    rw [c.second]
    change (c.e:K) * (ε^2*δ (δ (j h))) = _
    ring
  have e := Reduces.self c.e
  have ik := p.curv.inv one_ne_zero
  have g := (p.rate.add b).add (a.mul (p.shear.pow 2))
  have g' := i.add ((((((p.small.pow 2).mul e).mul two).mul a).mul p.shear).mul p.rate)
  have q := (((((three.mul p.small).mul e).mul a).mul dk).mul (ik.pow 4))
  constructor
  · convert p.small.mul (two.mul ((p.curv.mul g).sub (a.mul (ik.pow 3)))) using 1
    · simp only [y,ε,div_eq_mul_inv,←inv_pow]
    · ring
  · convert two.mul ((((p.small.mul e).mul dk).mul g).add (p.curv.mul g') |>.add q) using 1
    · simp only [y,ε,div_eq_mul_inv,←inv_pow]
      simp only [Derivation.leibniz_inv,Derivation.map_one_eq_zero,
        map_sub,Derivation.map_add,Derivation.leibniz,smul_eq_mul,dt,da,db,
        pow_succ,pow_zero]
      ring
    · ring

end QSR.Integration.Ord.AxisField.Fast
