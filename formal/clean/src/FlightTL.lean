import BasicTL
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
namespace CommonTL
open FaceZ





open CommonTB EndW0r Time0s Time0t
open CommonTF (Clock act frame_x)
variable {E ρ x : K} {d j v y χ t A B₀ C : ResidueField O} {p : Panel h O ρ d}

structure Reader (p : Panel h O ρ d) (E : K) (j : ResidueField O) : Prop where
  clock : Clock h O E
  dr : Reduces O (E*δ ρ/ρ) d
  scale : Reduces O (E/ρ) j
  de : Jet p (δ E) 1 0

theorem Jet.derive (z : Jet p x v y) (m : x∈intrinsic h)
    (g : Reader p E j) : Jet p (act E x) 0 (d*y) := by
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

theorem Jet.next (n : ℕ) (z : Jet p (E^n*x) v y) (m : x∈intrinsic h)
    (g : Reader p E j) : Jet p (E^(n+1)*δ x) (-(n:ResidueField O)*v) ((d-n)*y) := by
  have q := (z.derive (mul_mem (pow_mem g.clock.me n) m) g).sub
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

structure Flight (p : Panel h O ρ d) (E : K) (j χ t A B₀ C : ResidueField O) :
    Prop extends Reader p E j where
  part : E*W h=1
  ux : Jet p (E*X h) (-1) A
  uu : Jet p (E^2*k h^2) χ B₀
  ut : Jet p (E*torque h) t C

variable {g : Flight p E j χ t A B₀ C}

theorem Flight.transport (g : Flight p E j χ t A B₀ C) : d*B₀=2*χ*A := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have jt := g.uu.derive (mul_mem (pow_mem g.clock.me 2) (pow_mem mk 2)) g.toReader
  have expr := ((p.lit 2).mul (g.de.add g.ux)).mul g.uu
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have fr := (jt.sub expr).zero_rate (by
    rw [act,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,dk]
    have ze := Reduces.zero O
    convert ze using 1
    ring)
  rw [Nat.cast_ofNat] at fr
  linear_combination fr

theorem Flight.base (g : Flight p E j χ t A B₀ C) : Jet p E 0 j :=
  ⟨0,(map_zero _).symm,by rw [turn,map_zero,sub_zero];exact g.scale⟩

theorem Flight.w (g : Flight p E j χ t A B₀ C) : Jet p (E*W h) 1 0 := by
  rw [g.part]
  simpa only [Nat.cast_one] using p.lit 1

theorem ladder (f : Reader p E j) (m : x∈intrinsic h) (v0 : Jet p (E*x) v y) :
    Jet p (E^2*δ x) (-v) ((d-1)*y) ∧
    Jet p (E^3*δ (δ x)) (2*v) ((d-2)*((d-1)*y)) ∧
    Jet p (E^4*δ (δ (δ x))) (-6*v) ((d-3)*((d-2)*((d-1)*y))) ∧
    Jet p (E^5*δ (δ (δ (δ x)))) (24*v) ((d-4)*((d-3)*((d-2)*((d-1)*y)))) ∧
    Jet p (E^6*δ (δ (δ (δ (δ x))))) (-120*v) ((d-5)*((d-4)*((d-3)*((d-2)*((d-1)*y))))) := by
  have t0 : Jet p (E^1*x) v y := by rw [pow_one];exact v0
  have t1 := Jet.next 1 t0 m f
  rw [Nat.cast_one,neg_mul,one_mul] at t1
  have m1 := intrinsic_stable h _ m
  have t2 := Jet.next 2 t1 m1 f
  rw [Nat.cast_ofNat,neg_mul_neg] at t2
  have m2 := intrinsic_stable h _ m1
  have t3 := Jet.next 3 t2 m2 f
  rw [Nat.cast_ofNat,show -(3:ResidueField O)*(2*v)= -6*v by ring] at t3
  have m3 := intrinsic_stable h _ m2
  have t4 := Jet.next 4 t3 m3 f
  rw [Nat.cast_ofNat,show -(4:ResidueField O)*(-6*v)=24*v by ring] at t4
  have t5 := Jet.next 5 t4 (intrinsic_stable h _ m3) f
  rw [Nat.cast_ofNat,show -(5:ResidueField O)*(24*v)= -120*v by ring] at t5
  exact ⟨t1,t2,t3,t4,t5⟩

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
