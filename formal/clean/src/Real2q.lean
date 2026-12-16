import QuadMap2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

noncomputable def data2q {F : Type} [Field F] (a b l r5 r6 r7 r8 s p t w X Y B : F) : F :=
  let j := a*(3*l-r5)/s
  let A := s/t^2
  let L := profile2m a b l w r6 r7 r8 s
  let R := profileB2m a b l w r6 r7 r8 s/t
  quad2q (p+2) t w A j (a*b) L R (a*l/s) (l^2) X Y B

theorem data_reduces2q {P T W X Y B : K} {p t w x y z : ResidueField O}
    (co : ConstantsIn O) (a b l r5 r6 r7 r8 s : ℂ)
    (hp : Reduces O P p) (ht : Reduces O T t) (hw : Reduces O W w)
    (hx : Reduces O X x) (hy : Reduces O Y y) (hb : Reduces O B z)
    (nt : t≠0) :
    let f := algebraMap ℂ K
    let g := putConstant co
    Reduces O (data2q (f a) (f b) (f l) (f r5) (f r6) (f r7) (f r8) (f s) P T W X Y B)
              (data2q (g a) (g b) (g l) (g r5) (g r6) (g r7) (g r8) (g s) p t w x y z) := by
  intro f g
  have c := co.specialize
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using c (2:ℂ)
  have hr := ((c (a*(3*l-r5)/s)))
  have hh := c (a*l/s)
  have hL := ((c (a*b*(b*l+2*r6-9)-4*b^2*r8)).add
    ((c (b*l-4*r6-8*a*b*r8/s^2)).mul (hw.pow 2))).sub ((c (6*b*r7)).mul hw)
  have hR := ((c (s*b*l-4*s*r6-8*a*b*r8/s)).sub ((c (l^2+12*a*r7/s)).mul hw)).div ht nt
  simp only [map_sub,map_add,map_div₀,map_mul,map_ofNat,map_pow] at hr hh hL hR
  refine residue_quad2q (hp.add two) ht hw ((c s).div (ht.pow 2) (pow_ne_zero _ nt)) hr
    ((c a).mul (c b)) hL ?_ hh ((c l).pow 2) hx hy hb
  unfold profileB2m f g
  convert hR using 1 <;> ring

theorem data_center2q {F : Type} [Field F] [CharZero F] (a b l r5 r6 r7 r8 s p t w d : F) :
    let j := a*(3*l-r5)/s
    let A := s/t^2
    let L := profile2m a b l w r6 r7 r8 s
    let R := profileB2m a b l w r6 r7 r8 s/t
    data2q a b l r5 r6 r7 r8 s p t w (centerX2n p A t w d j)
      (centerY2n p A t w d j) (centerB2n p A t w d j)
      = gamma2o p A t w d j (a*b) L R (fixedZ2n a l d j w s) := by
  exact quad_center2q p (s/t^2) t w d (a*(3*l-r5)/s) (a*b)
    (profile2m a b l w r6 r7 r8 s) (profileB2m a b l w r6 r7 r8 s/t) (a*l/s) (l^2)

end QSR.Integration.Ord.AxisField.Lower
