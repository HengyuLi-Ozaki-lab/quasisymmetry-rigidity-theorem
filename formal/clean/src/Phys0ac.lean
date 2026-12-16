import Frame0ac
import Final0ab
import JetsGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}

noncomputable def wt (kD d v : ℤ) (i : ℕ) : ℤ :=
  if i=0 then kD else if i<41 then
    if i=1 then d*↑(0+1:ℕ)
    else if 17 ≤ i ∧ i ≤ 22 then d*↑(i-16)
    else if 23 ≤ i ∧ i ≤ 28 then d*↑(i-21)
    else if i=34 then d*↑(7:ℕ) else if i=35 then d*↑(8:ℕ) else 0
  else if i=41 then d else if i<52 then d*↑(i-41) else v+d*↑(i-52)

noncomputable def slots (h : Ready u m) (r : Remaining) (Z V : K) (j : ℕ) : K :=
  if j=41 then Z else if 52 ≤ j ∧ j<62 then δ^[j-52] V else symbolW0q h r j

theorem unslot (h : Ready u m) (r : Remaining) :
    slots h r (W h) (torque h)=symbolW0q h r := by
  funext j
  unfold slots
  split
  · next hj => subst j;rfl
  split
  · next hj =>
      simp only [symbolW0q,if_neg (show ¬j<41 by omega),if_neg (show j≠41 by omega),
        if_neg (show ¬j<52 by omega),if_pos hj.2,show torque h=inc (torsion h) from rfl]
  rfl

theorem frame (r : Remaining) (g : Place h O e ν)
    (ms : Reduces O s 0) (mt : Reduces O t 0) (mz : Reduces O z 0)
    (ns : s≠0) (nt : t≠0) (nz : z≠0)
    {a b c x y w l j n : ℤ}
    (eqk : s^a*t^b*z^c*k h=1)
    (eqe : s^x*t^y*z^w=e)
    (mZ : e*Z∈O) (mV : s^l*t^j*z^n*V∈O) (iv : V∈intrinsic h) :
    Frame O s t z (wt a x l) (wt b y j) (wt c w n) (slots h r Z V) := by
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨g.co,ms,mt,mz,ns,nt,nz,basis_ne h r,?_,?_⟩
  · change (s^(a+0)*t^(b+0)*z^(c+0)*(k h*realInclusion m.a))⁻¹∈O
    rw [add_zero,add_zero,add_zero,←mul_assoc,eqk,one_mul]
    exact ia
  have power (i : ℕ) : s^(x*(i:ℤ))*t^(y*(i:ℤ))*z^(w*(i:ℤ))=e^i := by
    rw [zpow_mul,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast,←mul_pow,←mul_pow,eqe]
  have kg (i : ℕ) : s^(x*(i:ℤ))*t^(y*(i:ℤ))*z^(w*(i:ℤ))*δ^[i] (k h)∈O := by
    rw [power]
    simpa only [one_mul] using multW1i h g.lg (intrinsic_jets h 0).1
      (show 1 * k h ∈ O by rw [one_mul]; exact as_member g.hk) i
  have jg (i : ℕ) : s^(x*((i+1:ℕ):ℤ))*t^(y*((i+1:ℕ):ℤ))*z^(w*((i+1:ℕ):ℤ))*δ^[i] (Third.j h)∈O := by
    have a := as_member g.hw
    rw [shear] at a
    have j0 := O.toSubring.mul_mem ia a
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (e*(_*Third.j h)) ∈ O.toSubring at j0
    rw [mul_left_comm,inv_mul_cancel_left₀ na] at j0
    rw [power,pow_succ']
    exact multW1i h g.lg (intrinsic_jets h 0).2 j0 i
  have wg : s^x*t^y*z^w*Z∈O := by rwa [eqe]
  have re (v : ℝ) : s^(0:ℤ)*t^(0:ℤ)*z^(0:ℤ)*realInclusion v∈O := by
    rw [zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,one_mul]; exact g.co (v:ℂ)
  have xg (i : ℕ) : s^(x*((i+1:ℕ):ℤ))*t^(y*((i+1:ℕ):ℤ))*z^(w*((i+1:ℕ):ℤ))*δ^[i] (X h)∈O := by
    rw [power,pow_succ']
    exact multW1i h g.lg (ShearGc.xmem h) (as_member g.hx) i
  have tg (i : ℕ) : s^(l+x*(i:ℤ))*t^(j+y*(i:ℤ))*z^(n+w*(i:ℤ))*δ^[i] V∈O := by
    have zz := multW1i h g.lg iv mV i
    rw [← power] at zz
    rw [zpow_add₀ ns,zpow_add₀ nt,zpow_add₀ nz]
    convert zz using 1
    ring
  intro i hi
  interval_cases i
  · change s^a*t^b*z^c*k h∈O; rw [eqk];exact O.one_mem
  · exact jg 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kg 1
  · exact kg 2
  · exact kg 3
  · exact kg 4
  · exact kg 5
  · exact kg 6
  · exact jg 1
  · exact jg 2
  · exact jg 3
  · exact jg 4
  · exact jg 5
  · exact jg 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kg 7
  · exact jg 7
  · exact re (r.f₄ 0)
  · exact re (r.f₄ 1)
  · exact re (r.f₄ 2)
  · exact re (r.f₄ 3)
  · exact re (r.f₄ 4)
  · exact wg
  · exact xg 0
  · exact xg 1
  · exact xg 2
  · exact xg 3
  · exact xg 4
  · exact xg 5
  · exact xg 6
  · exact xg 7
  · exact xg 8
  · exact xg 9
  · exact tg 0
  · exact tg 1
  · exact tg 2
  · exact tg 3
  · exact tg 4
  · exact tg 5
  · exact tg 6
  · exact tg 7
  · exact tg 8
  · exact tg 9
end QSR.Integration.Ord.AxisField.Lower.Triple0ac
