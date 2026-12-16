import ViewGh
import ObstacleGh
import TrackRGg
import TrackHGg
import LineRGg
import LineHGg
import LineJGg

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
      linear_combination (norm := ring) (-1/86625)*(-72*y-(1440*(9/16)+27960)*l)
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

end QSR.Integration.Ord.AxisField.Lower.FastGh
