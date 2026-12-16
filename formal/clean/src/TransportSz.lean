import OrbitRingsSz
import FinalGn

noncomputable section
namespace QSR.Integration.LiveSx.EndRead
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {O : ValuationSubring K}
variable {f g : m.interval → ℝ} {z t : K}

theorem reflect (mf : realRel h f z) (mg : realRel h g t) (eq : z=t) : f=g := by
  obtain ⟨a,ha,rfa⟩ := mf
  obtain ⟨b,hb,rgb⟩ := mg
  have e : a=b := inc_injective (ha.trans (eq.trans hb.symm))
  subst b
  funext s
  exact Complex.ofReal_injective ((rfa s).symm.trans (rgb s))

theorem unique (mf : realRel h f z) (mg : realRel h f t) : z=t := by
  exact sub_eq_zero.mp ((realBridge h).vanish ((realBridge h).sub mf mg) (fun _ => sub_self _))

theorem power (mf : realRel h f z) (n : ℕ) : realRel h (f^n) (z^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact (realBridge h).one
  | succ n ih => rw [pow_succ,pow_succ];exact (realBridge h).mul ih mf

theorem curv (h : Ready u m) (r : Remaining) : realRel h (m.params r).k (k h) :=
  ⟨curvature h,rfl,fun _ => rfl⟩

theorem invK (h : Ready u m) (r : Remaining) : realRel h (m.params r).k⁻¹ (k h)⁻¹ := by
  have e : realRel h (fun s => 1/(m.params r).k s) (1/k h) :=
    (realBridge h).div (realBridge h).one (curv h r) (fun s => (m.k_pos r s).ne')
  simp only [one_div] at e
  exact e

theorem massW (h : Ready u m) (r : Remaining) :
    realRel h (fun s => m.a*(m.params r).S s) (W h) :=
  ⟨scaled h,rfl,fun _ => rfl⟩

theorem realTau (h : Ready u m) (r : Remaining) :
    realRel h (m.params r).τ (torque h) :=
  ⟨torsion h,rfl,fun _ => rfl⟩

noncomputable def big (h : Ready u m) : Subring (m.interval → ℝ) where
  carrier := {f | ∃ z, realRel h f z}
  zero_mem' := ⟨_,(realBridge h).zero⟩
  one_mem' := ⟨_,(realBridge h).one⟩
  neg_mem' := by rintro _ ⟨z,mz⟩;exact ⟨_,(realBridge h).neg mz⟩
  add_mem' := by rintro _ _ ⟨z,mz⟩ ⟨t,mt⟩;exact ⟨_,(realBridge h).add mz mt⟩
  mul_mem' := by rintro _ _ ⟨z,mz⟩ ⟨t,mt⟩;exact ⟨_,(realBridge h).mul mz mt⟩

noncomputable def small (h : Ready u m) (O : ValuationSubring K) : Subring (m.interval → ℝ) where
  carrier := {f | ∃ z, realRel h f z ∧ z∈intrinsic h ∧ z∈O}
  zero_mem' := ⟨0,(realBridge h).zero,zero_mem _,O.zero_mem⟩
  one_mem' := ⟨1,(realBridge h).one,one_mem _,O.one_mem⟩
  neg_mem' := by
    rintro _ ⟨z,mz,iz,oz⟩
    exact ⟨-z,(realBridge h).neg mz,neg_mem iz,O.toSubring.neg_mem oz⟩
  add_mem' := by
    rintro _ _ ⟨z,mz,iz,oz⟩ ⟨t,mt,it,ot⟩
    exact ⟨z+t,(realBridge h).add mz mt,add_mem iz it,O.toSubring.add_mem oz ot⟩
  mul_mem' := by
    rintro _ _ ⟨z,mz,iz,oz⟩ ⟨t,mt,it,ot⟩
    exact ⟨z*t,(realBridge h).mul mz mt,mul_mem iz it,O.toSubring.mul_mem oz ot⟩

theorem dadd (r : Remaining) (mf : f∈big h) (mg : g∈big h) :
    (m.params r).D (f+g)=(m.params r).D f+(m.params r).D g := by
  obtain ⟨z,mz⟩ := mf
  obtain ⟨t,mt⟩ := mg
  exact reflect (real_rate h ((realBridge h).add mz mt))
    ((realBridge h).add (real_rate h mz) (real_rate h mt)) (map_add δ _ _)

theorem dmul (r : Remaining) (mf : f∈big h) (mg : g∈big h) :
    (m.params r).D (f*g)=(m.params r).D f*g+f*(m.params r).D g := by
  obtain ⟨z,mz⟩ := mf
  obtain ⟨t,mt⟩ := mg
  exact reflect (real_rate h ((realBridge h).mul mz mt))
    ((realBridge h).add ((realBridge h).mul (real_rate h mz) mt)
      ((realBridge h).mul mz (real_rate h mt))) (by
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring)

theorem dc (h : Ready u m) (r : Remaining) (c : ℝ) :
    (m.params r).D (fun _ => c)=0 :=
  reflect (real_rate h ((realBridge h).base c)) (realBridge h).zero
    (Derivation.map_algebraMap δ (c:ℂ))

end QSR.Integration.LiveSx.EndRead
