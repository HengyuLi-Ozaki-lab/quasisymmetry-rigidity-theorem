import ZeroTL
import BoundTM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}
structure Motion (p : Panel h O ρ d) (E : K) : Prop where
  clock : Clock h O E
  dr : Reduces O (E*δ ρ/ρ) d
  scale : Reduces O (E^2/ρ) 0
  de : CommonTL.Jet p (δ E) 1 0

theorem derive (z : CommonTL.Jet p x v y) (m : x∈intrinsic h)
    (g : Motion p E) : CommonTL.Jet p (act E x) 0 (d*y) := by
  obtain ⟨c,_,f⟩ := z
  have w := g.clock.still _ (div_mem (sub_mem m ((intrinsic h).algebraMap_mem c)) p.me)
    (as_member f)
  change Reduces O (E*δ ((x-turn c)/ρ)) 0 at w
  have u := (g.dr.mul f).add w
  rw [add_zero] at u
  have e := congrArg δ (mul_div_cancel₀ (x-turn c) p.ne)
  have hc : δ (turn c)=0 := δ.map_algebraMap _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,hc,sub_zero] at e
  refine ⟨0,(map_zero _).symm,?_⟩
  rw [act,turn,map_zero,sub_zero,←e]
  convert u using 1
  have ne := p.ne
  field_simp
  ring

theorem advance (n : ℕ) (z : CommonTL.Jet p (E^n*x) v y) (m : x∈intrinsic h)
    (g : Motion p E) : CommonTL.Jet p (E^(n+1)*δ x) (-(n:ResidueField O)*v) ((d-n)*y) := by
  have q := (derive z (mul_mem (pow_mem g.clock.me n) m) g).sub
    (((p.lit n).mul g.de).mul z)
  convert q using 1
  · unfold act
    cases n with
    | zero => rw [pow_zero,one_mul,pow_one,Nat.cast_zero];ring
    | succ n =>
      rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
      simp only [Nat.succ_sub_one,pow_succ]
      ring
  · ring
  ring


noncomputable def rawU (h : Ready u m) := eps h^2*k h^2
noncomputable def rawX (h : Ready u m) (i : ℕ) := eps h^(i+1)*δ^[i] (X h)
noncomputable def rawT (h : Ready u m) (i : ℕ) := eps h^i*δ^[i] (torque h)
noncomputable def seed (F : Type) [Field F] (i : ℕ) : F :=
  @Nat.rec (fun _ => F) (-1) (fun i y => -(↑(i+1):F)*y) i
noncomputable def corrX (h : Ready u m) (i : ℕ) := (rawX h i-seed K i)/eps h^2
noncomputable def corrU (h : Ready u m) (χ : ℂ) := (rawU h-turn χ)/eps h^2
noncomputable def drift (h : Ready u m) := (δ (eps h)-1)/eps h^2

def Label {F : Type} [Field F] (χ X0 : F) : Prop :=
  (χ= -9 ∧ X0=52/9) ∨ (χ=583/5 ∧ X0= -7796/583)

structure Site (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (χ : ℂ) :
    Prop extends Scene h r O χ 0 where
  lab : Label χ (Bound0y.tag m r:ℂ)
  rel : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0
  q : r.p₂ 1=0
  tv : torque h∈O

theorem site (s : Scene h r O χ 0) (rows : FieldRows h r)
    (f : forceW0m m r=0) : Site h r O χ := by
  have q := s.zero rows
  refine ⟨s,?_,?_,q,?_⟩
  · rcases s.law with ⟨e,_,x⟩|⟨e,_,x⟩|⟨_,d,_⟩
    · exact Or.inl ⟨e,x⟩
    · exact Or.inr ⟨e,x⟩
    norm_num at d
  · unfold forceW0m gForceW0m at f
    rw [q] at f
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (72:ℝ)≠0) (pow_ne_zero 2 m.a_ne))
    rw [mul_zero]
    linear_combination f
  have t := (s.bound rows).2.2
  rw [dv,turn,map_zero,sub_zero,mul_div_cancel_left₀ _ s.clock.ne] at t
  exact t

theorem scale (g : Clock h O E) (ne : ρ≠0) (me : ρ∈intrinsic h)
    (se : Reduces O ρ 0) (sm : Reduces O (E^2/ρ) 0) (de : (δ E-1)/E^2∈O) :
    ∃ (d : ResidueField O) (p : Panel h O ρ d), Motion p E ∧ PosIW1i d ∧ PosIW1i (2-d) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨d,j⟩ := EqualAD.datum _ (g.log _ me)
  have p : Panel h O ρ d := ⟨g.co,se,ne,me⟩
  have hE := g.ne
  have c := smulW1f sm de
  rw [mul_comm,div_mul_div_cancel₀ (pow_ne_zero 2 hE)] at c
  refine ⟨d,p,⟨g,j,sm,1,(map_one _).symm,by rw [turn,map_one];exact c⟩,g.strict _ me ne se _ j,
    g.strict _ (div_mem (pow_mem g.me 2) me) (div_ne_zero (pow_ne_zero _ hE) ne) sm _ ?_⟩
  convert (g.de.add g.de).sub j using 1
  · rw [div_eq_mul_inv (E^2) ρ,Derivation.leibniz,Derivation.leibniz_inv,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one]
    field_simp
    ring
  ring

theorem motion_small (m : Motion p E) {z : K} (hz : z/E^2∈O) : Reduces O (z/ρ) 0 := by
  have u := smulW1f m.scale hz
  rwa [mul_comm,div_mul_div_cancel₀ (pow_ne_zero 2 m.clock.ne)] at u

theorem shiftAct (E x : K) (i : ℕ) :
    E^(i+1)*δ x=act E (E^i*x)-(i:K)*δ E*(E^i*x) := by
  unfold act
  cases i with
  | zero => rw [pow_zero,one_mul,pow_one,Nat.cast_zero];ring
  | succ i =>
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
    simp only [Nat.succ_sub_one,pow_succ]
    ring

theorem shiftT (h : Ready u m) (i : ℕ) :
    rawT h (i+1)=act (eps h) (rawT h i)-(i:K)*δ (eps h)*rawT h i := by
  rw [rawT,Function.iterate_succ_apply',shiftAct]
  rfl

theorem shiftX (h : Ready u m) (i : ℕ) :
    rawX h (i+1)=act (eps h) (rawX h i)-(↑(i+1):K)*δ (eps h)*rawX h i := by
  rw [rawX,Function.iterate_succ_apply',shiftAct]
  rfl

theorem iter (h : Ready u m) {x : K} (mx : x∈intrinsic h) (i : ℕ) : δ^[i] x∈intrinsic h := by
  induction i with
  | zero => exact mx
  | succ i ih => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ih

theorem Site.t_mem (s : Site h r O χ) (i : ℕ) :
    rawT h i∈intrinsic h ∧ rawT h i∈O := by
  refine ⟨mul_mem (pow_mem s.clock.me i) (iter h (torsion_mem h) i),?_⟩
  induction i with
  | zero => rw [rawT,pow_zero,one_mul];exact s.tv
  | succ i ih =>
    have t : rawT h i∈intrinsic h := mul_mem (pow_mem s.clock.me i) (iter h (torsion_mem h) i)
    rw [shiftT]
    exact O.toSubring.sub_mem (as_member (s.clock.still _ t ih))
      (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring i)
        (as_member s.clock.de)) ih)

theorem Site.x_mem (s : Site h r O χ) (i : ℕ) :
    rawX h i∈intrinsic h ∧ rawX h i∈O := by
  refine ⟨mul_mem (pow_mem s.clock.me (i+1)) (iter h (frame_x h) i),?_⟩
  induction i with
  | zero => rw [rawX,pow_one];exact as_member s.rx
  | succ i ih =>
    have t : rawX h i∈intrinsic h := mul_mem (pow_mem s.clock.me (i+1)) (iter h (frame_x h) i)
    rw [shiftX]
    exact O.toSubring.sub_mem (as_member (s.clock.still _ t ih))
      (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring (i+1))
        (as_member s.clock.de)) ih)

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
