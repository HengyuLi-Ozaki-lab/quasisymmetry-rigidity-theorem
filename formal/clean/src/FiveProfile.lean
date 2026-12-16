import FiveProfileAlgebra

/-! Fifth-order pairing and fourth-order curl on the actual transverse
section. The new parameter is shared by every section with these profiles. -/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {ι : Type*} {d : Params ℝ ι} {m : Fin 5 → ℝ} {H : ι → Series (Vec ℝ)}
  {c q e s : ℝ} {F : Z → V} {P C : ℝ → ℝ} {i : ι} {A : Axes}

def newN3 (d : Params ℝ ι) (c q e : ℝ) (P C : ℝ → ℝ) :=
  thirdHalf (pressure P c q e) + thirdHalf (pairing C c q e) + 2 * c₁ d * d.C₂

private theorem smooth_congr {f l : Plane → ℝ} (h : smooth f) (a : f =ᶠ[𝓝 0] l) :
    smooth l := by
  filter_upwards [h,eventually_eventually_nhds.mpr a] with y hy ey
  exact hy.congr_of_eventuallyEq (EventuallyEq.symm ey)

variable (g : SectionData Ω B u p Ψ d m H c q e P C i s A F) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) (r : Profiles d c q e P C)
include g ho he hq r

theorem SectionData.pairFive :
    Agree 5 (conv dot (vecCoeff (mag A B q F s)) (vecCoeff (vel A F s))) (strengthPair d) := by
  obtain ⟨_,sv,sb⟩ := smooth_disk A he g.regular
  rw [← vec_dot sb sv,Taylor.congr (g.pairCurl ho he hq).1]
  exact profile_five d r.cs _ _ _ r.c0 r.c1 r.c2

theorem SectionData.pairWeighted :
    Agree 5 (conv dot (conv scale (coeff (fun z => M F (s,z))) (vecCoeff (mag A B q F s)))
      (vecCoeff (vel A F s)))
      (conv (· * ·) (coeff (fun z => M F (s,z))) (strengthPair d)) := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have area := (sp.D (1,0)).cross (sp.D (0,1))
  have sm := smooth_congr (sv.dot area) g.determinants.1
  have hz := r.cs.lift d.a d.b
  have eq : (fun z => dot (scale (M F (s,z)) (mag A B q F s z)) (vel A F s z)) =ᶠ[𝓝 0]
      (fun z => M F (s,z)) * (pairing C c q e ∘ quad d.a d.b) := by
    filter_upwards [(g.pairCurl ho he hq).1] with z hz'
    simp only [Pi.mul_apply,← hz']
    unfold dot scale
    ring
  rw [← vec_scale sm sb,← vec_dot (sb.scale sm) sv,Taylor.congr eq,Taylor.mul sm hz]
  exact Agree.product _ (Agree.refl 5 _) (profile_five d r.cs _ _ _ r.c0 r.c1 r.c2)

theorem SectionData.curlFour (j : ℕ) :
    conv dot (dX (vecCoeff (mag A B q F s))) (dY (vecCoeff (disp A F s))) 4 j -
    conv dot (dY (vecCoeff (mag A B q F s))) (dX (vecCoeff (disp A F s))) 4 j =
      target4 d m (newN3 d c q e P C) j := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have area := (sp.D (1,0)).cross (sp.D (0,1))
  have sm := smooth_congr (sv.dot area) g.determinants.1
  have si := smooth_congr (sb.dot area) g.determinants.2
  have sdp := r.ps.D.lift d.a d.b
  have sdc := r.cs.D.lift d.a d.b
  have wdp := slope_five d r.ps _ _ r.p1 r.p2
  have wdc := slope_five d r.cs _ _ r.c1 r.c2
  have h := Taylor.congr ((curl_disk A he g.regular).trans (g.pairCurl ho he hq).2)
  rw [Taylor.sub ((sb.D _).dot (sp.D _)) ((sb.D _).dot (sp.D _)),
    vec_dot (sb.D _) (sp.D _),vec_dot (sb.D _) (sp.D _),
    vec_X sb,vec_Y sb,vec_X sp,vec_Y sp,
    const_mul ((sm.prod sdp).plus (si.prod sdc)),
    Taylor.add (sm.prod sdp) (si.prod sdc),Taylor.mul sm sdp,Taylor.mul si sdc] at h
  have h4 := congrFun (congrFun h 4) j
  simp only [Pi.sub_apply,Pi.add_apply,neg_one_mul,
    Agree.product (· * ·) g.massJet (wdp.lower (by decide)) 4 le_rfl j,
    Agree.product (· * ·) g.fluxJet (wdc.lower (by decide)) 4 le_rfl j] at h4
  exact h4.trans (target4_eq d m _ _ j)

end QSR.Physical
