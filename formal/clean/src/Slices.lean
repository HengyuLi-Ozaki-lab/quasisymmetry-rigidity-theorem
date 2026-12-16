import Planar
import Profiles

/-! The section is in physical space, before the five equations of Disk.
The link with a particular periodic mark is made in Assembly2. -/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Matrix Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {ι : Type*} {d : Params ℝ ι} {m : Fin 5 → ℝ} {H : ι → Series (Vec ℝ)}
  {c q e s : ℝ} {F : Z → V} {P C : ℝ → ℝ} {i : ι} {A : Axes}

structure Profiles (d : Params ℝ ι) (c q e : ℝ) (P C : ℝ → ℝ) : Prop where
  ps : SmoothProfile (pressure P c q e)
  cs : SmoothProfile (pairing C c q e)
  c0 : pairing C c q e 0 = 1
  c1 : deriv (pairing C c q e) 0 = c₁ d
  c2 : deriv (deriv (pairing C c q e)) 0 = 2*d.C₂
  p1 : deriv (pressure P c q e) 0 = -d.lam-c₁ d
  p2 : deriv (deriv (pressure P c q e)) 0 = d.n₂-(c₁ d)^2-2*d.C₂

def ray (B : Target.Field) (q : ℝ) (F : Z → V) (s : ℝ) (z : Plane) :=
  z.1*beta B q F X (s,z) + z.2*beta B q F Y (s,z)

/-- These are geometric and profile data, not the strong equations. -/
structure SectionData (Ω : Set V) (B u : Target.Field) (p Ψ : Scalar) (d : Params ℝ ι)
    (m : Fin 5 → ℝ) (H : ι → Series (Vec ℝ)) (c q e : ℝ) (P C : ℝ → ℝ)
    (i : ι) (s : ℝ) (A : Axes) (F : Z → V) : Prop where
  regular : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (s,z) ∧ ContDiffAt ℝ ∞ F (s,z)
  labels : ∀ᶠ z : Plane in 𝓝 0, flux Ψ c q e F =ᶠ[𝓝 (s,z)] morse d.a d.b
  reps : ∀ᶠ z : Plane in 𝓝 0, p =ᶠ[𝓝[Ω] F (s,z)] P ∘ Ψ ∧
    (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F (s,z)] C ∘ Ψ ∧
    ContDiffAt ℝ 1 P (Ψ (F (s,z))) ∧ ContDiffAt ℝ 1 C (Ψ (F (s,z)))
  position : Agree 4 (vecCoeff (disp A F s)) (H i)
  velocity : Agree 4 (vecCoeff (vel A F s)) (arc d H i)
  massJet : Agree 4 (coeff (fun z => M F (s,z))) (mass d m)
  fluxJet : Agree 4 (coeff (fun z => I B q F (s,z))) (fluxI d m)
  gauge : Agree 4 (coeff (ray B q F s)) (radialTarget d)

variable (g : SectionData Ω B u p Ψ d m H c q e P C i s A F)
include g

theorem SectionData.magneticEq (hq : StrongQS Ω B p Ψ u) :
    (fun z => scale (M F (s,z)) (mag A B q F s z)) =ᶠ[𝓝 0]
      ((fun z => scale (I B q F (s,z)) (vel A F s z)) + spin d.a d.b (disp A F s)) := by
  filter_upwards [g.regular,g.labels,disp_X A g.regular,disp_Y A g.regular] with z hz hl hx hy
  have t := congrArg A.toMap (hz.1.magnetic_equation hq hl)
  rw [map_add,map_sub,map_smul,map_smul,map_smul,map_smul] at t
  simp only [Taylor.spin,Pi.add_apply,Pi.sub_apply,hx,hy]
  change M F (s,z) • A.toMap (magnetic B q F (s,z)) =
    I B q F (s,z) • A.toMap (col F S (s,z)) +
    ((d.b*z.1) • A.toMap (col F Y (s,z)) - (d.a*z.2) • A.toMap (col F X (s,z)))
  rw [t]
  abel

theorem SectionData.determinants :
    (fun z => dot (vel A F s z) (cross (vecD (1,0) (disp A F s) z)
      (vecD (0,1) (disp A F s) z))) =ᶠ[𝓝 0] (fun z => M F (s,z)) ∧
    (fun z => dot (mag A B q F s z) (cross (vecD (1,0) (disp A F s) z)
      (vecD (0,1) (disp A F s) z))) =ᶠ[𝓝 0] (fun z => I B q F (s,z)) := by
  constructor <;> filter_upwards [disp_X A g.regular,disp_Y A g.regular] with z hx hy <;>
    simp only [hx,hy,A.cross,vel,mag,A.dot,M,I]

theorem SectionData.radial :
    (fun z => dot (mag A B q F s z) (Euler (disp A F s) z)) =ᶠ[𝓝 0] ray B q F s := by
  filter_upwards [disp_X A g.regular,disp_Y A g.regular] with z hx hy
  simp only [Euler,Pi.add_apply,hx,hy]
  change dot (A.toMap (magnetic B q F (s,z)))
    (z.1 • A.toMap (col F X (s,z)) + z.2 • A.toMap (col F Y (s,z))) = _
  rw [← map_smul,← map_smul,← map_add,A.dot]
  simp only [ray,magnetic,beta,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem SectionData.pairCurl (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    (fun z => dot (mag A B q F s z) (vel A F s z)) =ᶠ[𝓝 0] pairing C c q e ∘ quad d.a d.b ∧
    (fun z => transverseCurl B q F (s,z)) =ᶠ[𝓝 0] fun z =>
      (-1:ℝ)*(((fun z => M F (s,z))*(deriv (pressure P c q e) ∘ quad d.a d.b) +
        (fun z => I B q F (s,z))*(deriv (pairing C c q e) ∘ quad d.a d.b)) z) := by
  constructor <;> filter_upwards [g.regular,g.labels,g.reps] with z hz hl hr
  · have h := (hz.1.profile_equations ho he hq e hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).1
    rw [hl.eq_of_nhds] at h
    simp only [mag,vel,A.dot,magnetic,smul_dotProduct,smul_eq_mul,inv_mul_eq_div]
    exact h
  · have h := (hz.1.profile_equations ho he hq e hr.1 hr.2.1 hr.2.2.1 hr.2.2.2).2
    rw [hl.eq_of_nhds] at h
    simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,h,morse,quad]
    ring

omit g in
private theorem sm_eq {f l : Plane → ℝ} (h : smooth f) (a : f =ᶠ[𝓝 0] l) : smooth l := by
  filter_upwards [h,eventually_eventually_nhds.mpr a] with y hy ey
  exact hy.congr_of_eventuallyEq (EventuallyEq.symm ey)

theorem SectionData.disk (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (r : Profiles d c q e P C) : Nonempty (Disk d m H i) := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have area := (sp.D (1,0)).cross (sp.D (0,1))
  obtain ⟨vm,vi⟩ := g.determinants
  obtain ⟨sc,wc,sdc,wdc⟩ := profileC d r.cs r.c0 r.c1 r.c2
  obtain ⟨sdp,wdp⟩ := profileP d r.ps r.p1 r.p2
  obtain ⟨betaS,rot⟩ := g.pairCurl ho he hq
  exact ⟨⟨disp A F s,vel A F s,mag A B q F s,fun z => M F (s,z),fun z => I B q F (s,z),
    pairing C c q e ∘ quad d.a d.b,ray B q F s,
    deriv (pressure P c q e) ∘ quad d.a d.b,deriv (pairing C c q e) ∘ quad d.a d.b,
    sp,sv,sb,sm_eq (sv.dot area) vm,sm_eq (sb.dot area) vi,sc,sm_eq (sb.dot sp.Euler) g.radial,
    sdp,sdc,g.position,g.velocity,g.massJet,g.fluxJet,wc,g.gauge,wdp,wdc,
    g.magneticEq hq,g.radial,betaS,vm,(curl_disk A he g.regular).trans rot⟩⟩

end QSR.Physical
