import Coeffs117
import Outer117
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}
variable {ρ E T V U F L G N C p₀ p₁ h₀ : K} {d t : ResidueField O}

theorem cancel117 (co : ConstantsIn O)
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (s : Seed110 O ρ E T V U F L G G 0 t 1) (ng : G ≠ 0)
    (tiny : Reduces O (G^2/E) 0)
    (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (du : ρ*δ U=L-(T+2*(V-1))*U)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h) (mv : V ∈ intrinsic h)
    (mu : U ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (mn : N ∈ intrinsic h) (mc : C ∈ intrinsic h)
    (mp₀ : p₀ ∈ intrinsic h) (mp₁ : p₁ ∈ intrinsic h) (mh₀ : h₀ ∈ intrinsic h)
    (rn : Reduces O N 1) (rc : Reduces O C 1)
    (dn : Reduces O ((ρ*δ N+N-1)/E) 0) (dc : Reduces O ((ρ*δ C+C-1)/E) 0)
    (sp₀ : Reduces O (p₀/G) 0) (sp₁ : Reduces O (p₁/G) 0) (sh₀ : Reduces O (h₀/G) 0)
    (dp₀ : Reduces O (ρ*δ p₀/E) 0) (dp₁ : Reduces O ((ρ*δ p₁+p₁)/E) 0)
    (dh₀ : Reduces O (ρ*δ h₀/E) 0)
    (sv : Reduces O ((V+2*T+G)/E) (1/2))
    (p : Reduces O (((V+2*T+U+G)/E-(N+T+p₀+p₁))/E) 0)
    (w : Reduces O (((F-L+V*T-U+G*V)/E-(-1+3*T+4*G+h₀))/E) 0)
    (f : Reduces O (((T*F+2*V*U+L)/E-(-8*T-4*G+3*E))/E) 0) :
    Reduces O ((G*T*(G+2*T)/E+11*G+32*T-13*E)/E) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let B := V+T+G
  let m' := (2*B+G*T+2*T*(T+1))/E
  let P := (V+2*T+U+G)/E
  let W := (F-L+V*T-U+G*V)/E
  let H := (T*F+2*V*U+L)/E
  let x := ρ*δ P+(2-V)*P-C*G
  let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have mB : B ∈ intrinsic h := add_mem (add_mem mv mt) mg
  have mm : m' ∈ intrinsic h := div_mem (add_mem (add_mem (mul_mem m2 mB) (mul_mem mg mt))
    (mul_mem (mul_mem m2 mt) (add_mem mt (one_mem _)))) me
  have mp : P ∈ intrinsic h := div_mem (add_mem (add_mem (add_mem mv (mul_mem m2 mt)) mu) mg) me
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have se : Reduces O (E/G) 0 := by simpa only [mul_zero] using s.se
  obtain ⟨dt₂,dG,_⟩ := small113 co ng tiny s.st s.sg s.rv s.rt s.rg s.sol
  have dT : Reduces O ((ρ*δ T-T)/E) (1/2) := by
    have q := dt₂.div two two_ne_zero
    rwa [mul_div_assoc (2:K),mul_div_cancel_left₀ _ two_ne_zero] at q
  have dp : Reduces O ((ρ*δ P-(1-N+T-p₁))/E) (1/2) := by
    have ma := add_mem (add_mem (add_mem mn mt) mp₀) mp₁
    change Reduces O ((P-(N+T+p₀+p₁))/E) 0 at p
    have err := rate105 h tan nd scale (sub_mem mp ma) p
    simp only [map_sub,map_add] at err
    convert (((err.add dn).add dT).add dp₀).add dp₁ using 1 <;> ring
  have hy : 2*y=x+W+(T+2*V-1)*P+2*C*G := (exact111 s dt dv du dg).1
  have hm : 2*((V-1)*m')=(1+T)*x+(T-1)*W+(T^2+2*T*V-2*T+6*V-5)*P-2*H :=
    (exact111 s dt dv du dg).2
  obtain ⟨vg,pg,ey,em,mg'⟩ := coeffs117 co s.ne ng tiny s.rv s.st s.sg se rn rc
    sp₀ sp₁ sh₀ sv dp p w f s.p rfl hy hm
  exact outer117 h co tan nd scale s.ne ng tiny s.rate dt dg me mt mg mn mc mp₀ mp₁ mh₀ mm
    rn rc s.rt s.rg s.rv dn dc dp₀ dp₁ dh₀ dT dG s.st s.sg sv p vg pg ey em mg' rfl rfl rfl

end QSR.Integration.Ord.AxisField.Lower

