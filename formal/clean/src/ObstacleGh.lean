import BezoutGg
import TipsGg
import DeltaGg
import TrackJGg


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

variable {s : K} {q : Params} {p : Probe h O} {a b e f : ℂ}

noncomputable def tower (s : K) (a b e f : ℂ) : K := s^2*(c a+s*(c b+s*(c e+s*c f)))

noncomputable def obstacle (q : Params) (s : K) :=
  tower s (fault2.start q) (fault3.start q) (fault4.start q) (fault5.start q)

theorem residual (g : Frame O s (point q s)) :
    Small O s (unitJ.read (fun i=>(guide i).atK q s)-obstacle q s) := by
  have t := residualJ g
  rw [Curve.mono_eq,Curve.mono_eq,Curve.mono_eq,Curve.mono_eq,
    fault2.frozen q s fixed2,fault3.frozen q s fixed3,
    fault4.frozen q s fixed4,fault5.frozen q s fixed5] at t
  convert t using 1
  unfold obstacle tower
  ring

theorem early {v : ℂ} (sm : s∈O) (em : Reduces O (s^2*p.M) 0) (z : Drift p s (tower s a b e f) v) :
    v=0 := by
  have sum (d : ℂ) (x : K) (m : x∈O) : c d+s*x∈O :=
    O.toSubring.add_mem (p.co _) (O.toSubring.mul_mem sm m)
  have m := sum a _ (sum b _ (sum e _ (p.co f)))
  have eq := z.value
  unfold tower at eq
  rw [←mul_assoc,mul_comm p.M,p.Λ.tiny (smulW1f em m)] at eq
  exact eq.symm

theorem late (sn : s≠0) (sm : Reduces O s 0) (m : p.M=(s^5)⁻¹)
    (v : Drift p s (tower s a b e f) 0) : a=0 ∧ b=0 ∧ e=0 ∧ f=0 := by
  have dec (y : K) (k : ℂ) (j : y∈O) (t : Reduces O (c k+s*y) 0) : k=0 := by
    have r := (p.co.specialize k).add (smulW1f sm j)
    rw [add_zero] at r
    exact (map_eq_zero_iff (putConstant p.co) (putConstant p.co).injective).mp (r.unique t)
  have mp := as_member sm
  have sum (d : ℂ) (x : K) (j : x∈O) : c d+s*x∈O :=
    O.toSubring.add_mem (p.co _) (O.toSubring.mul_mem mp j)
  have z : c 0=0 := map_zero _
  have A : a=0 := by
    apply dec _ _ (sum b _ (sum e _ (p.co f)))
    have t := smulW1f v.fine (O.pow_mem mp 2)
    unfold tower at t
    rw [m] at t
    convert t using 1
    field_simp <;> ring
  subst a
  have B : b=0 := by
    apply dec _ _ (sum e _ (p.co f))
    have t := smulW1f v.fine mp
    unfold tower at t
    rw [m,z,zero_add] at t
    convert t using 1
    field_simp <;> ring
  subst b
  have C : e=0 := by
    apply dec _ _ (p.co f)
    have t := v.fine
    unfold tower at t
    rw [m,z,zero_add,zero_add] at t
    convert t using 1
    field_simp <;> ring
  subst e
  have y := v.value
  rw [m,show (s^5)⁻¹*tower s 0 0 0 f=c f by unfold tower;rw [z,zero_add,zero_add,zero_add];field_simp <;> ring,
    p.Λ.constant] at y
  exact ⟨rfl,rfl,rfl,y⟩

theorem obstruction (sn : s≠0) (sm : Reduces O s 0) (m : p.M=(s^5)⁻¹)
    (v : Drift p s (obstacle q s) 0) : False := by
  obtain ⟨a,b,d,e⟩ := late sn sm m (show Drift p s (tower s (fault2.start q) (fault3.start q)
      (fault4.start q) (fault5.start q)) 0 from v)
  refine noFault q s ?_ ?_ ?_ ?_
  · rw [fault2.frozen q s fixed2,a];exact map_zero _
  · rw [fault3.frozen q s fixed3,b];exact map_zero _
  · rw [fault4.frozen q s fixed4,d];exact map_zero _
  · rw [fault5.frozen q s fixed5,e];exact map_zero _

end QSR.Integration.Ord.AxisField.Lower.FastGh
