import Track49
import Read49

/-! Initial data for the two weights in the ordinary fast chart.
The radial acceleration U need not vanish. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {O : ValuationSubring K}

structure Seed (h : Ready u m) (s : Scale O) (U V I T : ResidueField O) : Prop where
  base : ConstantsIn O
  curv : Fit h s 0 0 (fun t => Lead.k (low m t.val)) 1 (residue O s.e * residue O s.w)
  shear : Fit h s 0 0 (fun t => Lead.j (low m t.val)) 0 0
  dk : Fit h s 1 0 (fun t => Lead.d (low m t.val)) 1 (residue O s.w * U)
  dj : Fit h s 1 0 (fun t => Lead.e (low m t.val)) 0 (residue O s.w * V)
  ddk : Fit h s 2 1 (fun t => Lead.i (low m t.val)) U I
  ddj : Fit h s 2 1 (fun t => Lead.f (low m t.val)) V T

variable {h : Ready u m} {s : Scale O} {U V' I T : ResidueField O}

theorem Seed.constant (z : Seed h s U V' I T) (x : ℝ) :
    Fit h s 0 0 (fun _ => x) (putConstant z.base (x:ℂ)) 0 := Fit.const h s z.base x

theorem Seed.number (z : Seed h s U V' I T) (x : ℕ) :
    Fit h s 0 0 (fun _ => (x:ℝ)) x 0 := by
  simpa only [Complex.ofReal_natCast,map_natCast] using z.constant (x:ℝ)

theorem Fit.adjust {g : m.interval → ℝ} {n l : ℕ} {a b a' b' : ResidueField O}
    (p : Fit h s n l g a b) (pa : a = a') (pb : b = b') : Fit h s n l g a' b' :=
  pa ▸ pb ▸ p

theorem Fit.scalar_zero {r : Remaining} (rows : FieldRows h r)
    {a b c d : ResidueField O}
    (p : Fit h s 3 1 (fun t => Lead.total (Lead.par m r) (low m t.val)) a b)
    (q : Fit h s 4 1 (fun t => Lead.remainder (Lead.par m r) (low m t.val)) c d) :
    residue O s.e * residue O s.w * c + b = 0 := by
  obtain ⟨x,tx,_,dx⟩ := p
  obtain ⟨y,ty,yy,_⟩ := q
  have e := physical_rate h r rows tx ty
  have pp := (((Reduces.self s.e).mul (Reduces.self s.w)).mul yy).add dx
  refine pp.unique ?_
  rw [show (s.e:K)*(s.w:K)*(s.ε^4*(s.e:K)^1*y)+
    s.ε^(3+1)*(s.e:K)^(1+1)*(s.w:K)*δ x =
    s.ε^4*(s.e:K)^2*(s.w:K)*(y+δ x) by ring,e,mul_zero]
  exact Reduces.zero O

end QSR.Integration.Ord.AxisField.Fast
