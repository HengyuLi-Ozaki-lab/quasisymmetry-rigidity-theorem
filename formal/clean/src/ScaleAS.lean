import ShapeAS
import ReduceAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ τ : ℕ → K} {F x y H U Y L J : K}

theorem differential_bound (g : Tangent69 h O η) {z : K}
    (inside : z∈intrinsic h) (test : z/R∈O) : η*δ z/R∈O := by
  by_cases e : z=0
  · rw [e,map_zero,mul_zero,zero_div];exact O.zero_mem
  have t := O.toSubring.mul_mem (g.log z inside) test
  rwa [div_mul_div_comm,mul_comm z R,mul_div_mul_right _ _ e] at t

structure SmallSlots (O : ValuationSubring K) (τ : ℕ → K) (R : K) : Prop where
  c : τ 9/R∈O
  x : (τ 10)^2/R∈O
  y : τ 11/R∈O
  h : τ 12/R∈O
  u : (τ 13)^2/R∈O

theorem motionStage (co : ConstantsIn O) (g : Tangent69 h O η)
    (side : Side138 O σ) (ct : τ=shape σ F x y H U Y L J)
    (l : Motion h O η τ) (br : SmallSlots O τ R)
    (a : ∃ z, Reduces O (τ 2) z ∧ z≠0)
    (t : ∃ z, Reduces O (τ 14) z ∧ z≠0)
    (nf : τ 9≠0) (nr : R≠0) (sr : Reduces O R 0) : Stage O R τ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dY : τ 15/R∈O := by
    have q := differential_bound g (l.inside 11 (by decide)) br.y
    rwa [l.drive 11 (by decide),velocitySlot11] at q
  have dH : τ 16/R∈O := by
    have q := differential_bound g (l.inside 12 (by decide)) br.h
    rwa [l.drive 12 (by decide),velocitySlot12] at q
  have ddH : τ 17/R∈O := by
    have q := differential_bound g l.ih dH
    rwa [l.dh] at q
  have small (z : K) (hz : z/R∈O) : Reduces O z 0 := by
    have v := smulW1f sr hz
    rwa [mul_div_cancel₀ _ nr] at v
  have i0 : τ 0∈O := by rw [ct];exact side.mem 0
  have sq : τ 0^2= -1 := by rw [ct];exact side.sq
  obtain ⟨k,ik⟩ : ∃ k, Reduces O (τ 0) k := ⟨_,Reduces.self (⟨_,i0⟩ : O)⟩
  have nk : k≠0 := by
    have p := ik.pow 2
    rw [sq] at p
    have q := p.unique (Reduces.one O).neg
    intro u
    rw [u] at q
    norm_num at q
  have s9 := small _ br.c
  have s10 := of_square (small _ br.x)
  have s11 := small _ br.y
  have s12 := small _ br.h
  have s13 := of_square (small _ br.u)
  have mem : ∀ j, τ j∈O := by
    intro j
    by_cases h9 : j=9
    · subst j;exact as_member s9
    by_cases h10 : j=10
    · subst j;exact as_member s10
    by_cases h11 : j=11
    · subst j;exact as_member s11
    by_cases h12 : j=12
    · subst j;exact as_member s12
    by_cases h13 : j=13
    · subst j;exact as_member s13
    by_cases h15 : j=15
    · subst j;exact as_member (small _ dY)
    by_cases h16 : j=16
    · subst j;exact as_member (small _ dH)
    by_cases h17 : j=17
    · subst j;exact as_member (small _ ddH)
    simp only [ct,shape,h9,h10,h11,h12,h13,h15,h16,h17,if_false]
    exact side.mem _
  refine ⟨co,⟨nr,div_ne_zero nf nr,br.c,sr,sq,?_⟩,mem,a,t,⟨_,ik,nk⟩,s13,s9,s10,s11,s12⟩
  intro j _
  by_cases j9 : j=9
  · subst j
    change (τ 9)^2 / ((τ 9/R)^2*R^2)∈O
    rw [←mul_pow,div_mul_cancel₀ _ nr,div_self (pow_ne_zero _ nf)]
    exact O.one_mem
  have hm : mark 9 j=0 := if_neg j9
  rw [hm,pow_zero,one_mul]
  by_cases lo : j=10 ∨ j=13
  · rw [wt,if_pos lo,pow_one]
    rcases lo with rfl|rfl
    · exact br.x
    · exact br.u
  rw [wt,if_neg lo]
  split
  · next hi =>
    rw [←div_pow]
    apply O.pow_mem
    rcases hi with e|e|e|e|e|e
    · exact False.elim (j9 e)
    · subst j;exact br.y
    · subst j;exact br.h
    · subst j;exact dY
    · subst j;exact dH
    · subst j;exact ddH
  · rw [pow_zero,div_one]
    exact O.pow_mem (mem _) _

theorem transportRows (frame : Stage O R τ)
    (sub : (fun j => (substJet j).eval τ)=σ)
    (ne : η≠0) (integral : η^2/(τ 9*R^2)∈O)
    (rawP : Tiny134 O (η^2) (scaledRawP.eval σ))
    (rawH : Tiny134 O (η^2) (scaledRawH.eval σ))
    (rawG : Tiny134 O (η^2) (scaledRawG.eval σ)) : RawBounds O R τ := by
  constructor <;> rw [evalMap,sub] <;> apply rescale (pow_ne_zero _ ne) integral
  · exact rawP
  · exact rawH
  · exact rawG

end QSR.Integration.Ord.AxisField.Lower.OriginAS
