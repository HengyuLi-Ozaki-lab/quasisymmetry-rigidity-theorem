import CurveI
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


noncomputable def obsF (z r a b : K) : K := (((((96+((-96)*z))+(((-80)*(a^2))+(((-72)*b)+((-8)*(z^2)))))+(((8*(a^3))+(112*a))+(((-331776)*((r^5)*(z^3)))+(((-101376)*((r^4)*(z^2)))+((-6912)*((r^5)*(z^4)))))))+(((((-2880)*((r^2)*(z^2)))+((-528)*((r^3)*(z^4))))+(((-480)*(r*z))+(((-352)*(r*(z^2)))+((-192)*((r^2)*(z^3))))))+((((-32)*(r*(z^3)))+(((-4)*(b*z))+((-4)*(z*(a^2)))))+((4*(a*(z^2)))+((16*(a*b))+(40*(a*z)))))))+(((((48*((r^2)*(z^4)))+(1344*((r^3)*(z^3))))+((1920*(z*(r^2)))+((3456*((r^4)*(z^4)))+(50688*((r^3)*(z^2))))))+(((57600*((r^4)*(z^3)))+((442368*((r^6)*(z^3)))+(((-13824)*a)*((r^3)*(z^2)))))+((((-4992)*a)*(z*(r^2)))+((((-288)*a)*((r^3)*(z^3)))+(((-192)*b)*(r*z))))))+((((((-192)*r)*(z*(a^2)))+(((-4)*a)*(r*(z^3))))+((((-4)*b)*(r*(z^2)))+((((-4)*r)*((a^2)*(z^2)))+((72*a)*((r^2)*(z^3))))))+((((80*a)*(r*(z^2)))+(((768*b)*(z*(r^2)))+((768*z)*((a^2)*(r^2)))))+(((1056*a)*((r^2)*(z^2)))+(((1248*a)*(r*z))+((27648*a)*((r^4)*(z^2)))))))))

theorem obsF_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (obsF z r a b) (-8*n^2 - 96*n + 96) := by
  have t := ((((((num O 96).add (((num O 96).neg).mul rz)).add ((((num O 80).neg).mul (ra.pow 2)).add ((((num O 72).neg).mul rb).add (((num O 8).neg).mul (rz.pow 2))))).add ((((num O 8).mul (ra.pow 3)).add ((num O 112).mul ra)).add ((((num O 331776).neg).mul ((rr.pow 5).mul (rz.pow 3))).add ((((num O 101376).neg).mul ((rr.pow 4).mul (rz.pow 2))).add (((num O 6912).neg).mul ((rr.pow 5).mul (rz.pow 4))))))).add ((((((num O 2880).neg).mul ((rr.pow 2).mul (rz.pow 2))).add (((num O 528).neg).mul ((rr.pow 3).mul (rz.pow 4)))).add ((((num O 480).neg).mul (rr.mul rz)).add ((((num O 352).neg).mul (rr.mul (rz.pow 2))).add (((num O 192).neg).mul ((rr.pow 2).mul (rz.pow 3)))))).add (((((num O 32).neg).mul (rr.mul (rz.pow 3))).add ((((num O 4).neg).mul (rb.mul rz)).add (((num O 4).neg).mul (rz.mul (ra.pow 2))))).add (((num O 4).mul (ra.mul (rz.pow 2))).add (((num O 16).mul (ra.mul rb)).add ((num O 40).mul (ra.mul rz))))))).add ((((((num O 48).mul ((rr.pow 2).mul (rz.pow 4))).add ((num O 1344).mul ((rr.pow 3).mul (rz.pow 3)))).add (((num O 1920).mul (rz.mul (rr.pow 2))).add (((num O 3456).mul ((rr.pow 4).mul (rz.pow 4))).add ((num O 50688).mul ((rr.pow 3).mul (rz.pow 2)))))).add ((((num O 57600).mul ((rr.pow 4).mul (rz.pow 3))).add (((num O 442368).mul ((rr.pow 6).mul (rz.pow 3))).add ((((num O 13824).neg).mul ra).mul ((rr.pow 3).mul (rz.pow 2))))).add (((((num O 4992).neg).mul ra).mul (rz.mul (rr.pow 2))).add (((((num O 288).neg).mul ra).mul ((rr.pow 3).mul (rz.pow 3))).add ((((num O 192).neg).mul rb).mul (rr.mul rz)))))).add (((((((num O 192).neg).mul rr).mul (rz.mul (ra.pow 2))).add ((((num O 4).neg).mul ra).mul (rr.mul (rz.pow 3)))).add (((((num O 4).neg).mul rb).mul (rr.mul (rz.pow 2))).add (((((num O 4).neg).mul rr).mul ((ra.pow 2).mul (rz.pow 2))).add (((num O 72).mul ra).mul ((rr.pow 2).mul (rz.pow 3)))))).add (((((num O 80).mul ra).mul (rr.mul (rz.pow 2))).add ((((num O 768).mul rb).mul (rz.mul (rr.pow 2))).add (((num O 768).mul rz).mul ((ra.pow 2).mul (rr.pow 2))))).add ((((num O 1056).mul ra).mul ((rr.pow 2).mul (rz.pow 2))).add ((((num O 1248).mul ra).mul (rr.mul rz)).add (((num O 27648).mul ra).mul ((rr.pow 4).mul (rz.pow 2)))))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold obsF
  convert t using 1 <;> ring

noncomputable def obsJ (z r a b : K) : K := ((((-48)+((4*(z^2))+(8*b)))+((24*z)+(((-4608)*((r^3)*(z^2)))+((-960)*(z*(r^2))))))+((((-96)*((r^3)*(z^3)))+(((-4)*(r*(z^3)))+(24*((r^2)*(z^3)))))+(((32*(r*(z^2)))+(96*((r^2)*(z^2))))+((240*(r*z))+(9216*((r^4)*(z^2)))))))

theorem obsJ_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (obsJ z r a b) (4*n^2 + 24*n - 48) := by
  have t := (((((num O 48).neg).add (((num O 4).mul (rz.pow 2)).add ((num O 8).mul rb))).add (((num O 24).mul rz).add ((((num O 4608).neg).mul ((rr.pow 3).mul (rz.pow 2))).add (((num O 960).neg).mul (rz.mul (rr.pow 2)))))).add (((((num O 96).neg).mul ((rr.pow 3).mul (rz.pow 3))).add ((((num O 4).neg).mul (rr.mul (rz.pow 3))).add ((num O 24).mul ((rr.pow 2).mul (rz.pow 3))))).add ((((num O 32).mul (rr.mul (rz.pow 2))).add ((num O 96).mul ((rr.pow 2).mul (rz.pow 2)))).add (((num O 240).mul (rr.mul rz)).add ((num O 9216).mul ((rr.pow 4).mul (rz.pow 2)))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold obsJ
  convert t using 1 <;> ring

noncomputable def obsL (z r a b : K) : K := (((((-2304)*(z^3))+(((-864)*(z^4))+((-48)*(z^5))))+((((-2654208)*((r^4)*(z^4)))+((-663552)*((r^3)*(z^3))))+(((-82944)*(r*(z^3)))+((-55296)*((r^4)*(z^5))))))+(((((-13824)*((r^2)*(z^4)))+((-10368)*((r^2)*(z^5))))+(((-4608)*(r*(z^4)))+(1440*(r*(z^5)))))+(((41472*((r^3)*(z^5)))+(497664*((r^2)*(z^3))))+((718848*((r^3)*(z^4)))+(2654208*((r^5)*(z^4)))))))

theorem obsL_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0) :
    Reduces O (obsL z r a b) (-48*n^5 - 864*n^4 - 2304*n^3) := by
  have t := ((((((num O 2304).neg).mul (rz.pow 3)).add ((((num O 864).neg).mul (rz.pow 4)).add (((num O 48).neg).mul (rz.pow 5)))).add (((((num O 2654208).neg).mul ((rr.pow 4).mul (rz.pow 4))).add (((num O 663552).neg).mul ((rr.pow 3).mul (rz.pow 3)))).add ((((num O 82944).neg).mul (rr.mul (rz.pow 3))).add (((num O 55296).neg).mul ((rr.pow 4).mul (rz.pow 5)))))).add ((((((num O 13824).neg).mul ((rr.pow 2).mul (rz.pow 4))).add (((num O 10368).neg).mul ((rr.pow 2).mul (rz.pow 5)))).add ((((num O 4608).neg).mul (rr.mul (rz.pow 4))).add ((num O 1440).mul (rr.mul (rz.pow 5))))).add ((((num O 41472).mul ((rr.pow 3).mul (rz.pow 5))).add ((num O 497664).mul ((rr.pow 2).mul (rz.pow 3)))).add (((num O 718848).mul ((rr.pow 3).mul (rz.pow 4))).add ((num O 2654208).mul ((rr.pow 5).mul (rz.pow 4)))))))
  norm_num only [mul_zero,zero_mul,zero_add,add_zero,neg_zero] at t
  unfold obsL
  convert t using 1 <;> ring

theorem obs_eq (z r a b : K) :
    obs z r a b=a*obsF z r a b + b*obsJ z r a b + r^3*obsL z r a b := by
  unfold obs obsF obsJ obsL
  unfold rowL eqB2g px py
  ring

theorem obs_read (rz : Reduces O z n) (rr : Reduces O r 0)
    (ra : Reduces O a 0) (rb : Reduces O b 0)
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    Reduces O (N*obs z r a b) (A*(-8*n^2 - 96*n + 96) + C*(-48*n^5 - 864*n^4 - 2304*n^3) + U*(4*n^2 + 24*n - 48)) := by
  rw [obs_eq z r a b]
  convert prod sa sb sc (obsF_read rz rr ra rb) (obsJ_read rz rr ra rb)
    (obsL_read rz rr ra rb) using 1
  ring
end QSR.Integration.Ord.AxisField.Lower.CubicI
