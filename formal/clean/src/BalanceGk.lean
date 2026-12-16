import LinesGk
import ViewGk
import SelectGk
import FinalJt
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe
open FastGg.Taylor (Params Curve Frame Near Tilt Drift Small View point)
open FastGj (phase0 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 guide force fault2 fault3 fault4 fault5)
open FastGi (Run)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 155000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d w U V J N A1 A2 A3 A4 A5 : ℂ}

open FastGg (seriesVec)
open FastGi (unitR unitH unitJ)

theorem shear (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (L : Identities O s q) (M : Position p s q N Z Xv Tv U V J A1 A2 A3 A4 A5) :
    (2-d)*J+A2=0 := by
  have ms := as_member f.sm
  have z0 : Tilt p s Z (phase4.atK q s) 1 J :=
    ⟨by rw [←start4 q];exact phase4.near q f.co ms,M.dz⟩
  have nz : Near O s (2*s) 0 := ⟨2,by simpa only [map_ofNat] using f.co 2,by
    rw [show c 0=0 from map_zero _,zero_add,mul_comm]⟩
  have sh := ((shift f a phase4 f.mz M.dz M.du).add (z0.mul z0 ms).drift).add (M.dv.factor ms nz)
  rw [f.dz,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw)] at sh
  have z := (sh.add (Drift.negligible p f.sn ms a.M5 L.rowZ)).add M.e2
  have b : Drift p s 0 ((2-d)*J+A2) := by convert z using 1 <;> ring
  exact ident b (Drift.zero p s)

theorem linear_system
    (nd : d≠0) (t : ℂ)
    (r1 : (d-1)*A1=0) (r2 : (d-2)*A2=0) (r3 : (d-3)*A3=0)
    (r4 : (d-4)*A4=0) (r5 : (d-5)*A5=0)
    (z : (2-d)*J+A2=0)
    (r : 108*U+(162*J+ -36*(d*U))+A3=0)
    (j : -972*A1+(8424*U+17172*J)+A4+A5=0)
    (g : (((-7605*J)+(27*A1))+((1134*U)+(-216*(t*U))))+
      (((-54*(V*(d^2)))+(324*(t*J)))+((3402*(d*U))+((-108*d)*(t*U))))=0) :
    U=0 ∧ V=0 ∧ J=0 ∧ A1=0 ∧ A2=0 ∧ A3=0 ∧ A4=0 ∧ A5=0 := by
  have h2 : A2=0 := by
    by_cases b : d=2
    · rw [b,sub_self,zero_mul,zero_add] at z; exact z
    exact (mul_eq_zero.mp r2).resolve_left (sub_ne_zero.mpr b)
  have hj : J=0 := by
    by_cases b : d=2
    · rw [b] at r1 r3 r4 r5 r
      linear_combination (234*r-j-972*r1+234*r3-r4/2-r5/3)/20736
    rw [h2,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (Ne.symm b))
  have h3 : A3=0 := by
    by_cases b : d=3
    · rw [b,hj] at r
      linear_combination r
    exact (mul_eq_zero.mp r3).resolve_left (sub_ne_zero.mpr b)
  have hu : U=0 := by
    by_cases b : d=3
    · rw [b] at r1 r4 r5
      rw [hj] at j
      linear_combination (j+486*r1+r4+r5/2)/8424
    apply (mul_eq_zero.mp (show (d-3)*U=0 from by
      rw [hj,h3] at r
      linear_combination -r/36)).resolve_left (sub_ne_zero.mpr b)
  rw [hu,hj] at j
  have h1 : A1=0 := by
    by_cases b : d=1
    · rw [b] at r4 r5
      linear_combination -(j+r4/3+r5/4)/972
    exact (mul_eq_zero.mp r1).resolve_left (sub_ne_zero.mpr b)
  rw [h1] at j
  have h4 : A4=0 := by
    by_cases b : d=4
    · rw [b] at r5
      linear_combination j+r5
    exact (mul_eq_zero.mp r4).resolve_left (sub_ne_zero.mpr b)
  rw [h4] at j
  have h5 : A5=0 := by linear_combination j
  have hv : V=0 := by
    rw [hj,h1,hu] at g
    exact (mul_eq_zero.mp (show V*d^2=0 from by linear_combination -g/54)).resolve_right (pow_ne_zero 2 nd)
  exact ⟨hu,hv,hj,h1,h2,h3,h4,h5⟩

theorem close (f : Run h O s w q Z Xv Tv) (obs : FastGi.Observed O s q N Z Xv Tv)
    (L : Identities O s q) : False := by
  obtain ⟨p,d,U,V,J,A1,A2,A3,A4,A5,a,M⟩ := leading f N
  have ms := as_member f.sm
  have cv := comparisons f a L M
  have err {y : K} (e : Small O s y) := Drift.negligible p f.sn ms a.M5 e
  have r0 := ((lineR ms cv).add (err L.rowR)).add M.e3
  have h0 := (lineH ms cv).add (err L.rowH)
  have j0 := (((lineJ ms cv).add (err L.rowJ)).add M.e4).add M.e5
  rw [add_zero,sub_add_sub_cancel,sub_add_cancel] at r0
  rw [add_zero,sub_add_cancel] at h0
  rw [add_zero,show ∀ x y z w : K, x-y+(y-z-w)+z+w=x by intros;ring] at j0
  have r := ident r0 (err obs.1)
  have g := ident h0 (err obs.2.1)
  have j := ident j0 (err obs.2.2)
  have u1 := level f a M.du M.e1
  have u2 := level f a M.du M.e2
  have u3 := level f a M.du M.e3
  have u4 := level f a M.du M.e4
  have u5 := level f a M.du M.e5
  simp only [Nat.cast_one,Nat.cast_ofNat] at u1 u2 u3 u4 u5
  obtain ⟨hu,hv,hj,h1,h2,h3,h4,h5⟩ := linear_system a.good q.N u1 u2 u3 u4 u5
      (shear f a L M) r j g
  have pm := M.major hu hv hj h1 h2 h3 h4 h5
  have w2 := vanish (n:=2) (b:=fault2.start q) f.sn ms pm (h2 ▸ M.e2) (by decide)
  have w3 := vanish (n:=3) (b:=fault3.start q) f.sn ms pm (h3 ▸ M.e3) (by decide)
  have w4 := vanish (n:=4) (b:=fault4.start q) f.sn ms pm (h4 ▸ M.e4) (by decide)
  have w5 := vanish (n:=5) (b:=fault5.start q) f.sn ms pm (h5 ▸ M.e5) (by decide)
  refine TenJet.noCommon q.B q.D q.N ?_ ?_ ?_ ?_
  · exact frozen_zero TenJet.f2 (by decide +kernel) q (n:=18) w2 (by norm_num)
  · exact frozen_zero TenJet.f3 (by decide +kernel) q (n:=2304) w3 (by norm_num)
  · exact frozen_zero TenJet.f4 (by decide +kernel) q (n:=718848) w4 (by norm_num)
  · exact frozen_zero TenJet.f5 (by decide +kernel) q (n:=1656225792) w5 (by norm_num)

end QSR.Integration.Ord.AxisField.Lower.FastGk
