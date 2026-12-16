import NextBHg
import LinesBHg
import TrackRBHg
import TrackHBHg
import TrackJBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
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

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

def Observed (O : ValuationSubring K) (s : K) (q : Params) (Z : K) (Xv Tv : ℕ → K) : Prop :=
  Small O s (unitR.read (readings q s Z Xv Tv)) ∧
  Small O s (unitH.read (readings q s Z Xv Tv)) ∧
  Small O s (unitJ.read (readings q s Z Xv Tv))

structure Restriction (p : Probe h O) (s : K) (q : Params) (d U V J : ℂ) : Prop where
  shear : J=0
  rowR : linR d U V=0
  rowH : linH d U V=0
  rowJ : Drift p s (obstacle q s) (-(magJ*linJ d U V))

theorem balance (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (obs : Observed O s q Z Xv Tv)
    (M : Drift p s (Xv 0-phase5.atK q s) U)
    (T : Drift p s (Tv 0-phase10.atK q s) V)
    (D : Drift p s (Z-phase4.atK q s) J) : Restriction p s q d U V J := by
  have z := zZero f a M T D
  subst J
  have ms := as_member f.sm
  have w := comparisons f a M T D
  have zero {x y : K} {k b : ℂ} (n : k≠0) (u : Small O s x) (v : Small O s y)
      (t : Drift p s (x-y) (k*b)) : b=0 := by
    have r := Drift.negligible p f.sn ms a.M5 (u.add v.neg)
    rw [←sub_eq_add_neg] at r
    exact (mul_eq_zero.mp (t.value.symm.trans r.value)).resolve_left n
  refine ⟨rfl,zero nonzeroR obs.1 (residualR f.frame) (lineR ms w),
    zero nonzeroH obs.2.1 (residualH f.frame) (lineH ms w),?_⟩
  have t := ((Drift.negligible p f.sn ms a.M5 obs.2.2).sub
    (Drift.negligible p f.sn ms a.M5 (residual f.frame))).sub (lineJ ms w)
  change Drift p s (_-(_-obstacle q s)-(unitJ.read _-unitJ.read (fun i=>(guide i).atK q s))) _ at t
  rw [sub_sub_sub_cancel_left,sub_sub_cancel,sub_zero,zero_sub] at t
  exact t

theorem Restriction.zero (r : Restriction p s q d U V J) (sm : s∈O)
    (c3 : d≠3) (cm : 16*d+3≠0)
    (small : d=9/16 → Reduces O (s^2*p.M) 0) : U=0 ∧ V=0 ∧ J=0 := by
  have l := (mul_eq_zero.mp r.rowR).resolve_left (sub_ne_zero.mpr c3)
  have b := r.rowH
  unfold linH at b
  have lt : 48*(16*d-9)*(16*d+3)*V=0 := by
    linear_combination -72*b-(-96*d-648)*l
  have tv : V=0 := by
    by_cases k : 16*d-9=0
    · have eq : d=9/16 := by linear_combination k/16
      have z : -(magJ*linJ d U V)=0 := early sm (small eq) r.rowJ
      have y := (mul_eq_zero.mp (neg_eq_zero.mp z)).resolve_left nonzeroJ
      unfold linJ at y
      rw [eq] at l y
      linear_combination (norm := ring) (-4/50502375)*(-72*y-(209880*(9/16)+5301564)*l)
    exact (mul_eq_zero.mp lt).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) k) cm)
  rw [tv,mul_zero,add_zero] at l
  exact ⟨(mul_eq_zero.mp l).resolve_left (by norm_num),tv,r.shear⟩

theorem Restriction.impossible (r : Restriction p s q (35/16) U V J)
    (sn : s≠0) (sm : Reduces O s 0) (m : p.M=(s^5)⁻¹) : False := by
  obtain ⟨rfl,rfl,_⟩ := r.zero (as_member sm) (by norm_num) (by norm_num) (by norm_num)
  have j := r.rowJ
  unfold linJ at j
  simp only [mul_zero,add_zero,neg_zero] at j
  exact obstruction sn sm m j

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}
theorem fourth (g : FastTc.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ds : δ s/s= -X h) (obs : Observed O s q Z Xv Tv) :
    tiny4 O s (Xv 0-phase5.atK q s) ∧ tiny4 O s (Tv 0-phase10.atK q s) ∧
      tiny4 O s (Z-phase4.atK q s) := by
  by_contra n
  obtain ⟨a,b,c⟩ := f.gaps
  obtain ⟨p,d,U,V,J,r,dx,dt,dz,ne⟩ := lower g f ds a b c n
  have k := balance f r.toWeight obs dx dt dz
  exact ne (k.zero (as_member f.sm) r.hi r.lo r.low)

theorem fifthConflict (g : FastTc.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ds : δ s/s= -X h) (obs : Observed O s q Z Xv Tv) : False := by
  obtain ⟨rx,rt,rz⟩ := fourth g f ds obs
  obtain ⟨p,U,V,J,a,m,dx,dt,dz⟩ := upperProbe g f rx rt rz
  exact (balance f a obs dx dt dz).impossible f.sn f.sm m
end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

theorem noSeven (rows : FieldRows h r) (g : FastTc.Seven h r O w x t) (labels : FixedHg m r) : False := by
  have f := structure_of_seven g labels
  refine fifthConflict g f ?_ (FastHgB.physical g labels rows)
  rw [f.ds,mul_div_cancel_right₀ _ f.sn]
  unfold axisX
  rw [Function.iterate_zero_apply,pow_one,neg_mul,mul_div_cancel₀ _ ((map_ne_zero _).mpr f.nw)]

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end
