import FactorsBH
import FourBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {v u : ℕ → K} {x y z : K}
theorem Lens.center {v u : ℕ → K}
    (a : Lens O ρ θ σ τ v u) (c : Profiles O θ v u) (co : ConstantsIn O)
    (j : Matched O θ 1 (outg.product.eval v) (outg.product.eval u))
    (b : Matched O θ 1 (outb.product.eval v) (outb.product.eval u))
    (d : Matched O θ 1 (outc.product.eval v) (outc.product.eval u)) :
    Centered O u := by
  have r := (a.readRef j (c.unitG co)).num 16
  have s := (a.readRef b (c.unitB co)).num 16
  have m := (a.readRef d (c.unitC co)).num 16
  rw [Int.cast_ofNat,equationG] at r
  rw [Int.cast_ofNat,equationB] at s
  rw [Int.cast_ofNat,equationC] at m
  have k : Tiny134 O 1 (dlA u) := by
    have t : Tiny134 O 1 (vd.eval u) := by rw [Tiny134,div_one];exact a.rightV
    exact t.mul (ofNat_mem O.toSubring 4)
  obtain ⟨p,z,y⟩ := rank3 co (O.toSubring.mul_mem (a.close 0).right (a.close 4).right)
    (a.close 14).right (a.close 1).right r s m k
  obtain ⟨t,_,rt,nt⟩ := c.t.unit
  rw [dlP] at p
  rw [dlZ] at z
  rw [dlY,mul_assoc] at y
  constructor
  · have e := p.cancel rt nt
    rwa [Tiny134,div_one] at e
  · have e := unscale co 2 (by decide) z
    rwa [Tiny134,div_one] at e
  · have e := (unscale co 4 (by decide) y).cancel rt nt
    rwa [Tiny134,div_one] at e

structure Tight (O : ValuationSubring K) (θ : K) (v u : ℕ → K) : Prop where
  d9 : Tiny134 O θ (v 9-u 9)
  d11 : Tiny134 O θ (v 11-u 11)
  d12 : Tiny134 O θ (v 12-u 12)
  d13 : Tiny134 O θ (v 13-u 13)

theorem Lens.invert (a : Lens O ρ θ σ τ v u)
    (c : Profiles O θ v u) (s : Source O ρ θ σ τ)
    (f : Four O ρ θ σ τ) : Tight O θ v u := by
  have j := a.pull s.toCoupled passg (by decide) f.mJ
  have b := a.pull s.toCoupled passb (by decide) f.mB
  have d := a.pull s.toCoupled passc (by decide) f.mC
  have l := a.pull s.toCoupled passf (by decide) f.mF
  have st := a.center c s.co j b d
  have j' := c.subG (a.extract st j (c.unitG s.co))
  have b' := c.subB (a.extract st b (c.unitB s.co))
  have d' := c.subC (a.extract st d (c.unitC s.co))
  have f' := c.subF (a.extract st l (c.unitF s.co))
  obtain ⟨_,rw0,nw⟩ := c.rw
  obtain ⟨p,z,y,k⟩ := rank4 s.co (O.toSubring.mul_mem (a.close 0).right (a.close 4).right)
    (a.close 14).right rw0 nw j' b' d' f'
  obtain ⟨_,_,rt,nt⟩ := c.t.unit
  constructor
  · apply unscale s.co 16 (by decide)
    convert k using 1
    simp only [dlA,vd,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat,Nat.cast_ofNat]
    ring
  · refine Tiny134.cancel ?_ rt nt
    apply unscale s.co 16 (by decide)
    convert y using 1
    simp only [dlY,yd,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat,Nat.cast_ofNat,c.et]
    ring
  · refine Tiny134.cancel ?_ rt nt
    apply unscale s.co 16 (by decide)
    convert z using 1
    simp only [dlZ,zd,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat,Nat.cast_ofNat,c.et,c.e1]
    ring
  · refine Tiny134.cancel ?_ rt nt
    apply unscale s.co 16 (by decide)
    convert p using 1
    simp only [dlP,pd,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat,Nat.cast_ofNat,c.et]
    ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
