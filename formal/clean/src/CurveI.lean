import Assembly160
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}

variable {F : Type} [_root_.Field F]
noncomputable def px (z r : F) := -6*z*r+24*z*r^2
noncomputable def py (z r : F) := -12*z*r-24*z*(z-2)*r^2
noncomputable def gz (z r x : F) := z*(2-z+(x-2)*z*r)
noncomputable def gr (z r x : F) := r*(z-x-2*z*(x-2)*r)
noncomputable def dpx (z r s t : F) := (-6*r+24*r^2)*s+(-6*z+48*z*r)*t
noncomputable def dpy (z r s t : F) := (-12*r-48*(z-1)*r^2)*s+(-12*z-48*z*(z-2)*r)*t
noncomputable def rowL (z x y d : F) := eqB2g (x-2) z (d+4*z) y
noncomputable def rowQ (z x y d : F) := eqQ2g (x-2) z (d+4*z) y 0
noncomputable def obs (z r a b : F) := rowL z (px z r+a) (py z r+b) (4*z^2*r)
noncomputable def adot (z r a b : F) := py z r+b-dpx z r (gz z r (px z r+a)) (gr z r (px z r+a))
noncomputable def bdot (z r a b : F) := -rowQ z (px z r+a) (py z r+b) (4*z^2*r) -
    4*dpy z r (gz z r (px z r+a)) (gr z r (px z r+a))
noncomputable def cdot (z r a : F) := 3*r^2*gr z r (px z r+a)

theorem num (O : ValuationSubring K) (j : ℕ) : Reduces O (j:K) j :=
  ⟨(j:O),map_natCast O.subtype _,map_natCast _ _⟩

theorem prod (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U)
    (sc : Reduces O (N*r^3) C)
    {f j l : K} {F₀ J₀ L₀ : ResidueField O}
    (rf : Reduces O f F₀) (rj : Reduces O j J₀) (rl : Reduces O l L₀) :
    Reduces O (N*(a*f+b*j+r^3*l)) (A*F₀+U*J₀+C*L₀) := by
  rw [mul_add,mul_add,←mul_assoc,←mul_assoc N b,←mul_assoc N (r^3)]
  exact ((sa.mul rf).add (sb.mul rj)).add (sc.mul rl)

end QSR.Integration.Ord.AxisField.Lower.CubicI
