import NormalizeGt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGt
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f



variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {N κ β γ η θ : ℝ}

section Model
variable {E : Type} [_root_.Field E] [CharZero E]

noncomputable def quad (T J x : E) := x^2+2*T*x-2*T*J
noncomputable def cap (T J x : E) := -x^2+2*(1-2*T)*x+2*J+4*T-4*T^2

theorem label (C d m n Q : E)
    (q : -2*d= -4*m*n)
    (r : C^2-2*C*d+Q=4*m^2*n-n^2+(2*C-2*d-1)^2/4)
    (p : 2*C-2*d-1=2*n-2*m^2) :
    d=2*m*n ∧ C=d+1/2+n-m^2 ∧
    Q=4*(m+1/2)*(m+1/2-1)*(-n-1/2)^2 := by
  have d0 : d=2*m*n := by linear_combination -q/2
  have c0 : C=d+1/2+n-m^2 := by linear_combination p/2
  refine ⟨d0,c0,?_⟩
  subst C d
  linear_combination r
end Model

structure Orbit (h : Ready u m) (N κ β η T J : ℝ) (x s : K) : Prop where
  tr : Transcendental ℂ x
  nk : κ≠0
  nn : N≠0
  jpos : 0<1+2*J
  tpos : 0<T*(T-1)
  lab : 4*m.a*m.b^3=κ^2*T*(T-1)*J^2
  mu : η=N*(3/2-T)
  be : β*(m.b/m.a)=κ*((1-2*T)*J-T)
  dx : δ x=realInclusion N*s
  ds : δ s=realInclusion N*q68 h*(1-2*realInclusion T-x)
  sq : s^2=q68 h*cap (realInclusion T) (realInclusion J) x
  vu : radius (realInclusion m.b) (realInclusion κ) (U₀ h)=quad (realInclusion T) (realInclusion J) x
  vy : radius (realInclusion m.b) (realInclusion κ) (mass h)=x*s
  vp : 2*realInclusion m.b*P h=realInclusion κ*realInclusion m.a*(x+(1-2*realInclusion T)*realInclusion J)

theorem displacement {z : K} (tr : Transcendental ℂ z) (d : ℝ) :
    Transcendental ℂ (z-realInclusion d) := by
  obtain ⟨O,co,bad⟩ := place_over_field ℂ tr
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq0 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {z-realInclusion d})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (z-realInclusion d)
  rw [eq0] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  have iz : z-realInclusion d∈O := hv ▸ co v
  have q := O.toSubring.add_mem iz (show realInclusion d∈O from co _)
  rw [sub_add_cancel] at q
  exact bad q

theorem normal {z y : K} {a c p q r b n : ℝ}
    (g : Center z y a c p q r b n) :
    let x := z-realInclusion b
    let s := δ z / realInclusion a
    let t := realInclusion (b+1/2)
    let j := realInclusion (-n-1/2)
    δ x=realInclusion a*s ∧ δ s=realInclusion a*realInclusion c*(1-2*t-x) ∧ s^2=realInclusion c*cap t j x ∧ y=x*s := by
  intro x s t j
  have na : realInclusion a≠0 := (map_ne_zero realInclusion).mpr g.nn
  have xx : x≠0 := sub_ne_zero.mpr (not_real g.tr _)
  have dx : δ x=realInclusion a*s := by
    unfold x s
    rw [map_sub,constRate,sub_zero,mul_div_cancel₀ _ na]
  have sy : y=x*s := by
    apply mul_left_cancel₀ na
    rw [mul_left_comm]
    unfold s
    rw [mul_div_cancel₀ _ na]
    exact g.pointwise.symm
  have sq : s^2=realInclusion c*cap t j x := by
    unfold s
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 na)).mpr
    have eq := g.long
    simp only [S] at eq
    simp only [cap,t,j,x,map_neg,map_sub,map_add,map_div₀,map_ofNat,map_one]
    linear_combination eq
  refine ⟨dx,?_,sq,sy⟩
  have dy := g.drive
  rw [sy,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dx] at dy
  apply mul_left_cancel₀ xx
  simp only [G,cap,t,j,x,map_neg,map_sub,map_add,map_div₀,map_ofNat,map_one] at dy sq ⊢
  linear_combination dy - realInclusion a*sq

theorem Input.orbit (i : Input h N κ β γ η θ) :
    ∃ T J x s, Orbit h N κ β η T J x s := by
  let m0 := 1-η/N
  let n0 := Input.C m κ β γ-η*Input.d m κ β/N-2*m.b*θ/(κ*m.a*N)
  let T := m0+1/2
  let J := -n0-1/2
  let z := Input.z h κ β
  let x := z-realInclusion m0
  let s := δ z / realInclusion N
  have g := i.center
  obtain ⟨d0,c0,e0⟩ := label (Input.C m κ β γ) (Input.d m κ β) m0 n0 (16*m.a*m.b^3/κ^2) (shift _ g.tr _ _ _ _ _ g.pure g.negative.ne).1
    (shift _ g.tr _ _ _ _ _ g.pure g.negative.ne).2.1 (shift _ g.tr _ _ _ _ _ g.pure g.negative.ne).2.2
  change Input.d m κ β=2*m0*n0 at d0
  change Input.C m κ β γ=Input.d m κ β+1/2+n0-m0^2 at c0
  change 16*m.a*m.b^3/κ^2=4*T*(T-1)*J^2 at e0
  have eq : 4*m.a*m.b^3=κ^2*T*(T-1)*J^2 := by
    have v := (div_eq_iff (pow_ne_zero 2 i.nk)).mp e0
    linear_combination v/4
  have tp : 0<T*(T-1) := by
    have pos : 0< (κ^2*J^2)*(T*(T-1)) := by
      rw [show κ^2*J^2*(T*(T-1))=4*m.a*m.b^3 by linear_combination -eq,
        show 4*m.a*m.b^3 = 4*(m.a*m.b)*m.b^2 by ring]
      exact mul_pos (mul_pos (by norm_num) m.laws.elliptic) (sq_pos_of_ne_zero (Input.bne m))
    exact pos_of_mul_pos_right pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨dx,ds,sq,sy⟩ := normal g
  refine ⟨T,J,x,s,displacement g.tr m0,i.nk,i.nn,?_,tp,eq,?_,?_,dx,?_,?_,?_,?_,?_⟩
  · have nn : n0 < 0 := g.negative
    unfold J
    rw [show 1+2*(-n0-1/2)= -n0*2 by ring]
    exact mul_pos (neg_pos.mpr nn) (by norm_num)
  · unfold T m0
    have h := i.nn
    field_simp
    ring
  · unfold Input.d offset at d0
    have na := m.a_ne
    have nk := i.nk
    have rel : β*m.b/(κ*m.a)=2*m0*n0-1/2 := by linear_combination d0
    have rr := (div_eq_iff (mul_ne_zero nk na)).mp rel
    unfold T J
    apply mul_right_cancel₀ na
    rw [mul_assoc,div_mul_cancel₀ _ na]
    linear_combination rr
  · rw [map_mul] at ds
    exact ds
  · rw [map_mul] at sq
    exact sq
  · rw [i.vu,c0,d0]
    change z^2+z+realInclusion (2*m0*n0+1/2+n0-m0^2) = _
    simp only [quad,T,J,x,map_neg,map_sub,map_add,map_mul,map_pow,map_div₀,map_ofNat,map_one]
    ring
  · rw [←Input.ydef]
    exact sy
  · rw [i.vp,d0]
    change _*(z+realInclusion (2*m0*n0)) = _
    simp only [T,J,x,map_neg,map_sub,map_add,map_mul,map_div₀,map_ofNat,map_one]
    ring

end QSR.Integration.Ord.AxisField.Lower.HarmonicGt
