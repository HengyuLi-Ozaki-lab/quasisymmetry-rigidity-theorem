import Assembly9

/-! Retain the actual moving disk throughout the measurement. The generator
flow gives equality to every order. The initial gauge is used only through
degree four, with no condition on the fifth radial coefficient. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {c q K lam ε : ℝ} {P C : ℝ → ℝ} {F : Physical.Z → V}

structure Moving.Fixed (B : Target.Field) (q : ℝ) (F : Physical.Z → V) (s : ℝ) : Prop where
  sameM : Moving.massAt F s = Moving.massAt F 0
  sameI : Moving.minorAt B q F s = Moving.minorAt B q F 0
  sameRay : coeff (ray B q F s) = coeff (ray B q F 0)

theorem Moving.Initial.retain (ini : Moving.Initial m u p K c q P C F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) :
    ∃ (r : Remaining) (l : Fin 5 → ℝ) (A : ℝ → Axes),
      (∀ i, Moving.Slice m u p (measured r K c q (Ψ m.x) P C) l c q P C A F i) ∧
      (∀ i : m.interval, Moving.Fixed B q F i.val) := by
  let j : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have at0 := ((ini.flow j).regular ax.ratio ax.speed).self_of_nhds
  have ct : grad Ψ (F (j.val,0)) = 0 := by
    rw [ini.center j]
    exact (Moving.point m j.property).2.1
  have ex := ini.xCol j
  have ey := ini.yCol j
  rw [← ini.center j] at ex ey
  obtain ⟨mv,iv⟩ := Moving.center_masses ho he hq ax at0 ct ex ey
  let U := Moving.massAt F 0
  let W := Moving.minorAt B q F 0
  let base := measured Moving.blank K c q (Ψ m.x) P C
  let R := Moving.recover m base U W
  have low : Moving.Low U W := ⟨mv,iv,ini.mx,ini.ix,ini.my,ini.iy⟩
  obtain ⟨hm,hi⟩ := Moving.reconstruct m base low
  have rg := Moving.radial_recover (U:=U) (W:=W) m base (Moving.common U) hm hi
  have fix (i : m.interval) : Moving.Fixed B q F i.val := by
    obtain ⟨a,b,d⟩ := (ini.flow i).jet_equalities ho he hq
    exact ⟨a,b,d⟩
  have spatial (i : m.interval) :
      Moving.SpatialSlice m u p (measured R K c q (Ψ m.x) P C) (Moving.common U) c q P C F i := by
    have f := ini.flow i
    have same : Ψ (F (i.val,0)) = Ψ m.x := by
      rw [ini.center i]
      obtain ⟨ins,cr,_⟩ := Moving.point m i.property
      obtain ⟨ins0,cr0,_⟩ := m.arc.points 0 m.arc.origin
      rw [m.arc.mark] at ins0 cr0
      exact QSR.EndpointProfile.flux_axis_value_constant hq.flux (subset_closure ins)
        (subset_closure ins0) cr cr0
    refine ⟨ini.center i,ini.smooth i,f.regular ax.ratio ax.speed,ini.xCol i,ini.yCol i,
      f.flux_disk hq ini.labels,f.profiles hq ax.ratio ax.speed ini.pressure (ini.pair i)
        (by rw [same]; exact ini.sp) (by rw [same]; exact ini.sc),?_,?_,?_⟩
    · rw [← Moving.massAt,(fix i).sameM]
      exact hm
    · rw [← Moving.minorAt,(fix i).sameI]
      exact hi
    · rw [(fix i).sameRay]
      have gu : Agree 4 (coeff (ray B q F 0)) (Moving.rawRadial (m.params base) U W) := ini.gauge
      rw [rg] at gu
      exact gu
  obtain ⟨A,slices⟩ := Moving.slices_of_spatial ho he hq spatial
  exact ⟨R,Moving.common U,A,slices,fix⟩

namespace Ord.Lead.Perm.Body

theorem moving_fixed (h : Ready u m) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ (r : Remaining) (l : Fin 5 → ℝ) (c q : ℝ) (P C : ℝ → ℝ) (A : ℝ → Axes) (F : Physical.Z → V),
      q^2 = m.h ∧ Profiles (m.params r) c q (Ψ m.x) P C ∧
      (∀ i, Moving.Slice m u p r l c q P C A F i) ∧
      (∀ i : m.interval, Moving.Fixed B q F i.val) := by
  obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
  obtain ⟨T,un⟩ := Plate.exists_unphased ho he hq ax h
  obtain ⟨R,sh⟩ := Plate.realize ho he hq ax un
  obtain ⟨ix,iy⟩ := Plate.forced ho he hq ax h sh
  obtain ⟨P,C,F,disk⟩ := Plate.recover ho he hq ax h sh ix iy
  have flow := disk.initial ho he hq ax h
  obtain ⟨r,l,A,slices,fix⟩ := flow.retain ho he hq ax
  let i : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have origin : m.path i.val = m.x := by simpa [i,Mark.path,unitCurve] using m.arc.mark
  have hit := (slices i).center.trans origin
  have cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] m.x] C ∘ Ψ := by
    rw [← hit]
    exact (slices i).reps.self_of_nhds.2.1
  obtain ⟨q2,pro⟩ :=
    profiles_at_mark m r ho he hq ax (slices i).atF.self_of_nhds hit flow.pressure cm flow.sp flow.sc
  exact ⟨measured r K c q (Ψ m.x) P C,l,c,q,P,C,A,F,q2,pro,slices,fix⟩

end Ord.Lead.Perm.Body
end QSR.Integration
