import DiffAAJ
import DiffRAJ
import DiffDAJ
import DiffHAJ
import DiffZAJ
import RowPAJ
import RowHAJ
import RowGAJ
import FinishAJ
import PackageAJ
import GeometryAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem bridge {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd aa bb ll ss l5 l6 l7 l8 : K}
    {a b lam w t j S r5 r6 r7 r8 : ResidueField O}
    (co : ConstantsIn O) (g : Tangent69 h O η)
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd)
    (sq : 4*aa^2-ss^2=0) (sj : 4*aa*ll-ss*jj=0)
    (sq₀ : 4*a^2-S^2=0) (sj₀ : 4*a*lam-S*j=0) (jl₀ : 4*lam^2-j^2=0)
    (ns : S≠0) (nt : t≠0) (nw : w≠0) (tr : 4*a*b+7*w^2≠0)
    (da : Pair74 h O η 1 a 0) (db : Pair74 h O η 1 b 0)
    (ds : Pair74 h O η 1 S 0) (dj : Pair74 h O η 1 j 0)
    (dw : Pair74 h O η 1 w 0) (dt : Pair74 h O η 1 t (2*t))
    (ra : Reduces O aa a) (rb : Reduces O bb b) (rl : Reduces O ll lam)
    (rs : Reduces O ss S) (rt : Reduces O tt t) (rw₀ : Reduces O ww w) (rj : Reduces O jj j)
    (rwd : Reduces O wwd (S/t-w^2-a*b))
    (p5 : Reduces O l5 r5) (p6 : Reduces O l6 r6) (p7 : Reduces O l7 r7) (p8 : Reduces O l8 r8)
    (ru : Reduces O uu 1) (rv : Reduces O vv 0)
    (rp : Reduces O xx1 0) (rd : Reduces O xx2 0) (rf : Reduces O xx3 0)
    (rh : Reduces O yy2 0) (rg : Reduces O yy3 0)
    (tinyP : Tiny134 O (η^2) (scaledP2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (ss*uu) (ss*vv) (ss*yy2) (ss*yy3) η))
    (tinyH : Tiny134 O (η^2) (scaledH2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (ss*uu) (ss*vv) (ss*yy2) (ss*yy3) η))
    (tinyG : Tiny134 O (η^2) (scaledG2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (ss*uu) (ss*vv) (ss*yy2) (ss*yy3) η)) : False := by
  have re := g.tiny
  obtain ⟨ρ,A,R,D,H,F,G,Z,E,ee,rm,rr,lu,lv,lP,lN,lJ,lH,lG,le,nz⟩ :=
    package co g.ne re ru rv rp rd rf rh rg rt rw₀ rj
  have la := Quad.still η ρ ra
  have lb := Quad.still η ρ rb
  have llam := Quad.still η ρ rl
  have ls := Quad.still η ρ rs
  have lt := Quad.still η ρ rt
  have lw := Quad.still η ρ rw₀
  have lj := Quad.still η ρ rj
  have lwd := Quad.still η ρ rwd
  have l5' := Quad.still η ρ p5
  have l6' := Quad.still η ρ p6
  have l7' := Quad.still η ρ p7
  have l8' := Quad.still η ρ p8
  have lx : Quad O η ρ (1-η*ww) 1 (-ww) 1 (-ww) 1 (-w) 0 0 0 := by
    refine ⟨?_,fixed _ (Reduces.one O),fixed _ rw₀.neg,?_⟩
    · simpa only [zero_mul,sub_zero] using (Reduces.one O).sub (re.mul rw₀)
    · convert Reduces.zero O using 1
      ring
  have ly : Quad O η ρ (ss*uu) (ss*uu) 0 ss 0 S 0 (E*S*j/4 + E*S*t/8 - 7*E*S*w/8 - S*Z) 0 0 := by
    convert ls.mul ee re lu using 1 <;> ring
  have lv₁ : Quad O η ρ (ss*vv) (ss*vv) 0 0 0 0 0 (S*Z) 0 0 := by
    convert ls.mul ee re lv using 1 <;> ring
  have lg : Quad O η ρ (ss*yy2) (-ss*uu*vv^2 - 2*ss*vv) (ss*ww/2) 0 (ss*ww/2)
      0 (S*w/2) (-2*S*Z) 0 (H*S) := by
    convert ls.mul ee re lH using 1 <;> ring
  have li : Quad O η ρ (ss*yy3) (8*ss*uu*vv^2 - ss*vv^3 + 4*ss*vv) (-ss*ww) 0 (-ss*ww)
      0 (-S*w) (4*S*Z) 0 (G*S) := by
    convert ls.mul ee re lG using 1 <;> ring
  have vP := rowP co sq sj sq₀ sj₀ jl₀ ns nt g.ne ee re rm rr lu.c0 lv.c0 rs
    tinyP la lb llam lw lt l5' l6' l7' l8' lx lP lN lJ ly lv₁ lg li le
  have vH := rowH co sq sj sq₀ sj₀ jl₀ ns nt g.ne ee re rm rr lu.c0 lv.c0 rs
    tinyH la lb llam lw lt l5' l6' l7' l8' lx lP lN lJ ly lv₁ lg li le
  have vG := rowG co sq sj sq₀ sj₀ jl₀ ns nt g.ne ee re rm rr lu.c0 lv.c0 rs
    tinyG la lb llam lw lt l5' l6' l7' l8' lx lP lN lJ ly lv₁ lg li le
  have rz : Reduces O (ρ*(η*vv)) Z := by
    simpa only [mul_assoc,sub_zero] using lv.c0.step
  have dA := f.pairA lP.adj (diffA co nt ee re rm rr lu lv lP lN lJ lH lG lt lw lj lwd le)
  have dR := f.pairR rr (diffR co nt ee re rm rr lu lv lP lN lJ lH lG lt lw lj lwd le)
  have dD := f.pairD lN.adj (diffD co nt ee re rm rr lu lv lP lN lJ lH lG lt lw lj lwd le)
  have dH := f.pairH lH.adj (diffH co nt ee re rm rr lu lv lP lN lJ lH lG lt lw lj lwd le)
  have dZ := f.pairZ rz (diffZ co nt ee re rm rr lu lv lP lN lJ lH lG lt lw lj lwd le)
  exact finish co g nt nw tr da db ds dj dw dt dZ (f.energy rp re rwd ee) dA dR dD dH vP vH vG nz

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
