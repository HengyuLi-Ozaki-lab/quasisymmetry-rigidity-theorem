import Clock0af
import Frame0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

variable {γ : K} {d v : ResidueField O}
variable {V Z : K}

theorem nextRead {z : K} (a : ReadAt h O e γ z d v) (g : Place h O e κ) :
    ReadAt h O e (γ*e) (δ z) (d+1) (d*v) := by
  have ne := g.ne
  have ng := a.ng
  refine ⟨mul_mem a.mg g.me,mul_ne_zero ng ne,intrinsic_stable h _ a.mz,?_,
    jetW1i h g.still a.mg ng a.mz a.dg a.value⟩
  rw [neg_add]
  convert a.dg.add g.de using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem go {z : K} (a : ReadAt h O e γ z d v) (g : Place h O e κ) (j : ℕ) :
    ReadAt h O e (γ*e^j) (δ^[j] z) (d+j) (rf d j*v) := by
  induction j with
  | zero => simpa only [pow_zero,mul_one,Function.iterate_zero_apply,Nat.cast_zero,
      add_zero,show rf d 0=1 from rfl,one_mul] using a
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc,Nat.cast_succ,←add_assoc]
    rw [show rf d (i+1)=(d+i)*rf d i from rfl,mul_assoc (d+(i:ResidueField O))]
    exact nextRead ih g

theorem simple {z : K} (g : Place h O e κ) (mz : z∈intrinsic h) (vz : Reduces O (e*z) v) :
    ReadAt h O e e z 1 v :=
  ⟨g.me,g.ne,mz,by rw [mul_div_cancel_left₀ _ g.ne];exact g.de,vz⟩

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

end QSR.Integration.Ord.AxisField.Lower.Small0af
