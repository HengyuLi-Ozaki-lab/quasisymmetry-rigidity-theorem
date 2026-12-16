import PivotAF
import DerivTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d A B C : ResidueField O}


structure Clock (h : Ready u m) (O : ValuationSubring K) (E : K) : Prop where
  co : ConstantsIn O
  me : E∈intrinsic h
  se : Reduces O E 0
  ne : E≠0
  log : LogW1e h O E
  still : Still75 h O E
  de : Reduces O (δ E) 1
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 →
    ∀ d, Reduces O (E*δ z/z) d → PosIW1i d

noncomputable def gap (E z : K) := act E z - z

theorem select (O : ValuationSubring K) (nv : v≠0)
    (n : ¬(x/v∈O ∧ y/v∈O ∧ z/v∈O)) :
    ∃ ρ : K, ρ≠0 ∧ (ρ=x ∨ ρ=y ∨ ρ=z) ∧ x/ρ∈O ∧ y/ρ∈O ∧ z/ρ∈O ∧
      Reduces O (v/ρ) 0 := by
  obtain ⟨ρ,nr,k,u,w,f,_⟩ := LastAF.choose O nv x y z
  have t : ρ/v∉O := fun a => n ⟨LastAF.transRatio u a nr, LastAF.transRatio w a nr, LastAF.transRatio f a nr⟩
  refine ⟨ρ,nr,k.resolve_left (fun q => t (by rw [q,div_self nv];exact O.one_mem)),u,w,f,?_⟩
  rw [small_iff (div_ne_zero nv nr),inv_div]
  exact t

theorem pick {P : K → Prop} (c : ρ=x ∨ ρ=y ∨ ρ=z)
    (a : P x) (b : P y) (f : P z) : P ρ := by
  rcases c with rfl|rfl|rfl
  · exact a
  · exact b
  · exact f

theorem Clock.frame (g : Clock h O E)
    (ms : Reduces O s 0) (ns : s≠0)
    (mr : ρ∈intrinsic h) (nr : ρ≠0)
    (es : E/s∈O) (rs : ρ/s∈O) (st : Reduces O (s^2/ρ) 0) :
    ∃ d, Frame h O E s ρ d ∧ PosIW1i d ∧ PosIW1i (2-d) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨d,rate⟩ := EqualAD.datum _ (g.log _ mr)
  have p : Frame h O E s ρ d := ⟨g.co,g.me,ms,ns,mr,nr,es,rs,st,g.still,g.log,rate⟩
  have sr := smulW1f ms rs
  rw [mul_div_cancel₀ _ ns] at sr
  have ne := g.ne
  refine ⟨d,p,g.strict _ mr nr sr d rate,g.strict _ (div_mem (pow_mem g.me 2) mr)
    (div_ne_zero (pow_ne_zero _ ne) nr) p.second _ ?_⟩
  convert (g.de.add g.de).sub rate using 1
  · rw [div_eq_mul_inv (E^2) ρ,Derivation.leibniz,Derivation.leibniz_inv,
      Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one]
    field_simp
    ring
  ring

theorem Clock.gapMem (g : Clock h O E) (mx : x∈intrinsic h) : gap E x∈intrinsic h :=
  sub_mem (mul_mem g.me (intrinsic_stable h _ mx)) mx

theorem Clock.gapBound (g : Clock h O E) (mx : x∈intrinsic h) (a : x/s∈O) :
    gap E x/s∈O := by
  by_cases nz : x=0
  · rw [nz,gap,act,map_zero,mul_zero,sub_zero,zero_div]
    exact O.zero_mem
  have q := O.toSubring.mul_mem (g.log _ mx) a
  rw [div_mul_div_cancel₀ nz] at q
  rw [gap,act,sub_div]
  exact O.toSubring.sub_mem q a

theorem Clock.rateNotOne (g : Clock h O E) (nr : ρ≠0) (mr : ρ∈intrinsic h)
    (small : Reduces O (E/ρ) 0) (rate : Reduces O (E*δ ρ/ρ) d) : d≠1 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ne := g.ne
  have e : Reduces O (E*δ (E/ρ)/(E/ρ)) (1-d) := by
    convert g.de.sub rate using 1
    rw [div_eq_mul_inv E ρ,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  exact fun eq => nonzeroIW1i (g.strict _ (div_mem g.me mr) (div_ne_zero ne nr) small _ e)
    (sub_eq_zero.mpr eq.symm)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
