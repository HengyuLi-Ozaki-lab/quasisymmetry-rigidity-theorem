import LeadingTn
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t S U V₀ : ℂ}
variable {b θ μ G : ℝ}

theorem First.simple (g : First h r O w t S U V₀) (j : Joint h r b θ μ 0) :
    μ=0 ∧ alpha m r=4*(m.a*m.b)*θ := by
  have a := g.jointRate j
  rw [map_zero,zero_mul,mul_zero] at a
  let x : ℂ := -(↑(b*(alpha m r-4*(m.a*m.b)*θ)):ℂ)+w*(↑(4*(m.a*m.b)*μ):ℂ)
  have x0 : Reduces O (c x) 0 := by
    unfold x c
    rw [map_add,map_neg,map_mul]
    rw [zero_sub] at a
    exact a.residue g.site.tangent
  have eq : x=0 := (putConstant g.site.co).injective (by
    rw [map_zero];exact (g.site.co.specialize x).unique x0)
  have k : realInclusion (b*(alpha m r-4*(m.a*m.b)*θ))=c w*realInclusion (4*(m.a*m.b)*μ) := by
    have u := congrArg c eq
    unfold x c at u
    rw [map_add,map_neg,map_mul,map_zero] at u
    exact neg_add_eq_zero.mp u
  have sq : c w^2= -realInclusion (m.a*m.b) := by rw [q_real h];exact g.squareW
  have z := BoundedGn.imaginary realInclusion m.laws.elliptic sq _ k
  have nz : m.a*m.b≠0 := m.laws.elliptic.ne'
  have bn : b≠0 := by
    rw [show b=2*(m.a*m.b) from (sub_eq_zero.mp j.hg.symm)]
    exact mul_ne_zero (by norm_num) nz
  rw [z,map_zero,mul_zero] at k
  refine ⟨(mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) nz),?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((map_eq_zero realInclusion).mp k)).resolve_left bn)

theorem First.singular (g : First h r O w t S U V₀) (j : Joint h r b θ μ 0) :
    ∃ β γ : ℝ, P h^2-realInclusion (alpha m r)*U₀ h-realInclusion β*P h=realInclusion γ := by
  obtain ⟨z,a⟩ := g.simple j
  have bn : b=2*(m.a*m.b) := sub_eq_zero.mp j.hg.symm
  have cm := j.eq
  rw [z,map_zero,zero_mul,zero_mul,zero_add,add_zero,zero_mul,add_zero] at cm
  have f := j.speed
  unfold defect pred at f
  rw [z,map_zero] at f
  have ac : 2*realInclusion b*realInclusion θ=realInclusion (alpha m r) := by
    simp only [bn,a,map_mul,map_ofNat];ring
  rw [ac] at cm
  have nb := (map_ne_zero realInclusion).mpr (show b≠0 by rw [bn];exact mul_ne_zero (by norm_num) m.laws.elliptic.ne')
  refine ⟨-(alpha m r/b),realConstantW1e ?_ ?_⟩
  · simp only [map_sub,sq,Derivation.leibniz,smul_eq_mul,deltaR0h,mul_zero,add_zero,zero_add]
    rw [map_neg,map_div₀]
    field_simp
    linear_combination 2*realInclusion b*cm+realInclusion (alpha m r)*f
  simp only [map_sub,map_pow,map_mul,conjR0h,U₀,realK,realP]
end QSR.Integration.Ord.AxisField.Lower.LinearTk
