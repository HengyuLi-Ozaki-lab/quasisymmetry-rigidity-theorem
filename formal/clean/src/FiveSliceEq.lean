import FiveSlice

/-! Equalities of the full untruncated series on each transported disk.
All scalar sources in these identities are measured on the disk at time zero.
No fifth-order choice of gauge occurs in any premise. -/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor QSR.Integration
open Set Filter
open scoped Topology
open private sm_eq from Slices

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {ι : Type*} {d : Params ℝ ι} {m : Fin 5 → ℝ} {H : ι → Series (Vec ℝ)}
  {c q e s : ℝ} {F : Z → V} {P C : ℝ → ℝ} {i : ι} {A : Axes}
  (g : SectionData Ω B u p Ψ d m H c q e P C i s A F) (he : Equilibrium Ω B p)
  (hq : StrongQS Ω B p Ψ u) (fix : Moving.Fixed B q F s)

include g he fix

theorem SectionData.fullVolume :
    conv dot (vecCoeff (vel A F s)) (conv cross (dX (vecCoeff (disp A F s)))
      (dY (vecCoeff (disp A F s)))) = Moving.massAt F 0 := by
  obtain ⟨sp,sv,_⟩ := smooth_disk A he g.regular
  have h := Taylor.congr g.determinants.1
  rw [vec_dot sv ((sp.D _).cross (sp.D _)),vec_cross (sp.D _) (sp.D _),
    vec_X sp,vec_Y sp] at h
  exact h.trans fix.sameM

theorem SectionData.fullMinor :
    conv dot (vecCoeff (mag A B q F s)) (conv cross (dX (vecCoeff (disp A F s)))
      (dY (vecCoeff (disp A F s)))) = Moving.minorAt B q F 0 := by
  obtain ⟨sp,_,sb⟩ := smooth_disk A he g.regular
  have h := Taylor.congr g.determinants.2
  rw [vec_dot sb ((sp.D _).cross (sp.D _)),vec_cross (sp.D _) (sp.D _),
    vec_X sp,vec_Y sp] at h
  exact h.trans fix.sameI

theorem SectionData.fullRadial :
    conv dot (vecCoeff (mag A B q F s)) (Gauged.radial (vecCoeff (disp A F s))) =
      coeff (ray B q F 0) := by
  obtain ⟨sp,_,sb⟩ := smooth_disk A he g.regular
  have h := Taylor.congr g.radial
  rw [vec_dot sb sp.Euler,vec_radial sp] at h
  exact h.trans fix.sameRay

include hq

theorem SectionData.fullField :
    conv scale (Moving.massAt F 0) (vecCoeff (mag A B q F s)) =
      conv scale (Moving.minorAt B q F 0) (vecCoeff (vel A F s)) +
      jterm d (vecCoeff (disp A F s)) := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have area := (sp.D (1,0)).cross (sp.D (0,1))
  have sm := sm_eq (sv.dot area) g.determinants.1
  have si := sm_eq (sb.dot area) g.determinants.2
  have h := vec_congr (g.magneticEq hq)
  rw [vec_scale sm sb,vec_add (sv.scale si) (sp.spin ..),vec_scale si sv,vec_spin sp d] at h
  rw [← fix.sameM,← fix.sameI]
  exact h

theorem SectionData.fullInner {G : Triple} (hg : smoothVec G) :
    conv dot (conv scale (Moving.minorAt B q F 0) (vecCoeff (vel A F s)) +
        jterm d (vecCoeff (disp A F s))) (vecCoeff G) =
      conv (· * ·) (Moving.massAt F 0) (conv dot (vecCoeff (mag A B q F s)) (vecCoeff G)) := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have sm := sm_eq (sv.dot ((sp.D (1,0)).cross (sp.D (0,1)))) g.determinants.1
  have eq : (fun z => dot (scale (M F (s,z)) (mag A B q F s z)) (G z)) =
      (fun z => M F (s,z)) * (fun z => dot (mag A B q F s z) (G z)) := by
    funext z
    simp only [Pi.mul_apply,dot,scale]
    ring
  rw [← g.fullField he hq fix,← fix.sameM,Moving.massAt,← vec_scale sm sb,
    ← vec_dot (sb.scale sm) hg,eq,Taylor.mul sm (sb.dot hg),vec_dot sb hg]

theorem SectionData.fullRadialNum :
    conv dot (conv scale (Moving.minorAt B q F 0) (vecCoeff (vel A F s)) +
        jterm d (vecCoeff (disp A F s))) (Gauged.radial (vecCoeff (disp A F s))) =
      conv (· * ·) (Moving.massAt F 0) (coeff (ray B q F 0)) := by
  have sp := (smooth_disk A he g.regular).1
  rw [← vec_radial sp,g.fullInner he hq fix sp.Euler,vec_radial sp,g.fullRadial he fix]

theorem SectionData.fullPairNum :
    conv dot (conv scale (Moving.minorAt B q F 0) (vecCoeff (vel A F s)) +
        jterm d (vecCoeff (disp A F s))) (vecCoeff (vel A F s)) =
      conv (· * ·) (Moving.massAt F 0)
        (conv dot (vecCoeff (mag A B q F s)) (vecCoeff (vel A F s))) :=
  g.fullInner he hq fix (smooth_disk A he g.regular).2.1

end QSR.Physical
