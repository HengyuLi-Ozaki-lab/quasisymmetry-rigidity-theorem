import DriveAM
import DriftAM
import RatesAM
import PickAM
import ReadPAM
import ReadHAM
import ReadGAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}

open CrossAJ

theorem bridge {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd aa bb ll l5 l6 l7 l8 : K}
    {u v a b lam w t w₀ r5 r6 r7 r8 : ResidueField O}
    (co : ConstantsIn O) (g : Tangent69 h O η)
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd)
    (na : a≠0) (nt : t≠0) (nw : w≠0)
    (eq : 2*u^2 + 4*u*v + v^2 - 2=0) (nz : 2*u+v≠0) (nv : v≠0)
    (du : Pair74 h O η 1 u ((1+u^2)*v)) (dv : Pair74 h O η 1 v (-2*v+u*v^2))
    (dt : Pair74 h O η 1 t (t*(2+u*v)))
    (dw : Pair74 h O η 1 w 0) (dj : Pair74 h O η 1 (2*lam) 0)
    (ra : Reduces O aa a) (rb : Reduces O bb b) (rl : Reduces O ll lam)
    (rt : Reduces O tt t) (rw₀ : Reduces O ww w) (rwd : Reduces O wwd w₀)
    (p5 : Reduces O l5 r5) (p6 : Reduces O l6 r6) (p7 : Reduces O l7 r7) (p8 : Reduces O l8 r8)
    (ru : Reduces O uu u) (rp : Reduces O xx1 (-u*v))
    (tinyP : Tiny134 O (η^2) (scaledP2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (2*aa*uu) (2*aa*vv) (2*aa*yy2) (2*aa*yy3) η))
    (tinyH : Tiny134 O (η^2) (scaledH2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (2*aa*uu) (2*aa*vv) (2*aa*yy2) (2*aa*yy3) η))
    (tinyG : Tiny134 O (η^2) (scaledG2j aa bb ll ww tt l5 l6 l7 l8 (1-η*ww) xx1 xx2 xx3 (2*aa*uu) (2*aa*vv) (2*aa*yy2) (2*aa*yy3) η)) : False := by
  have re := g.tiny
  obtain ⟨rv,rd,rf,rh,rg⟩ := jets co g f ru rp rwd du dv
  obtain ⟨ρ,A,R,D,H,F,G,E,rr,le,lP,lN,lJ,lH,lG,nz₀⟩ :=
    collect g.ne re ru rv rp rd rf rh rg
  have la := fixed ρ ra
  have lb := fixed ρ rb
  have llam := fixed ρ rl
  have lt := fixed ρ rt
  have lw := fixed ρ rw₀
  have l5' := fixed ρ p5
  have l6' := fixed ρ p6
  have l7' := fixed ρ p7
  have l8' := fixed ρ p8
  have lx : Lin O ρ (1-η*ww) 1 1 (-E*w) := by
    convert (fixed ρ (Reduces.one O)).sub (le.mul lw) using 1 <;> ring
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rs := r2.mul ra
  have ly := fixed ρ (rs.mul ru)
  have lv := fixed ρ (rs.mul rv)
  have lg : Lin O ρ (2*aa*yy2) (-2*aa*uu*vv^2 - 4*aa*vv) (-2*a*u*v^2 - 4*a*v) (2*H*a) := by
    convert (fixed ρ rs).mul lH using 1 <;> ring
  have li : Lin O ρ (2*aa*yy3) (16*aa*uu*vv^2 - 2*aa*vv^3 + 8*aa*vv)
      (16*a*u*v^2 - 2*a*v^3 + 8*a*v) (2*G*a) := by
    convert (fixed ρ rs).mul lG using 1 <;> ring
  have vP := readP co na nt g.ne rr ru rv eq tinyP la lb llam lw lt l5' l6' l7' l8'
    lx lP lN lJ ly lv lg li le
  have vH := readH co na nt g.ne rr ru rv eq tinyH la lb llam lw lt l5' l6' l7' l8'
    lx lP lN lJ ly lv lg li le
  have vG := readG co na nt g.ne rr ru rv eq tinyG la lb llam lw lt l5' l6' l7' l8'
    lx lP lN lJ ly lv lg li le
  obtain ⟨dA,dR,dD,dH⟩ := transfer f eq rr ru rv rwd le lP lN lJ lH lG
  exact drive co g eq nz nv nw du dv dt dw dj (evolve g f rp rwd le) dA dR dD dH vP vH vG nz₀

end QSR.Integration.Ord.AxisField.Lower.CrossAM
