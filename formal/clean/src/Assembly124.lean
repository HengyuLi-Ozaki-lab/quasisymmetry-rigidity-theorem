import Ratios124
import Lift124
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {ρ E T V G : K} {t μ d : ResidueField O}

/-- Differentiate before specialization. The residue need not have been
lifted from the constant field. -/
theorem coefficient124 (tan : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (ng : G ≠ 0)
    (mg : G ∈ intrinsic h) (rg : Reduces O G 0) (dg : Reduces O (ρ*δ G/G) 1)
    {p k : K} {a b c e : ResidueField O}
    (fp : Flow124 h O ρ G p a b) (fk : Flow124 h O ρ G k c e)
    (sp : Reduces O (p/G) c) : b=c := by
  have s : Reduces O ((p-G*k)/G) 0 := by
    rw [sub_div,mul_div_cancel_left₀ _ ng]
    simpa only [sub_self] using sp.sub fk.red
  have z := rate105 h tan nd scale (sub_mem fp.mem (mul_mem mg fk.mem)) s
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at z
  have c₀ : Reduces O (ρ*δ p/G) c := by
    convert (z.add (dg.mul fk.red)).add (rg.mul fk.der) using 1 <;> ring
  exact fp.der.unique c₀

theorem fifthTest124 (co : ConstantsIn O)
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (ng : G ≠ 0) (ne : E ≠ 0) (nu : μ ≠ 0)
    (mg : G ∈ intrinsic h) (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h)
    (rg : Reduces O G 0) (st : Reduces O (T/G) t) (tiny : Reduces O (G^2/E) μ)
    (dt : Reduces O ((ρ*δ T-T)/E) ((1+μ*t*(3+4*t))/2))
    (dg : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (dg₁ : Reduces O (ρ*δ G/G) 1)
    (vg : Reduces O (V/G) (-2*t-1)) (rate : ρ*δ E=(1-(V-1))*E) :
    let x := T/G
    let y := G^2/E
    Flow124 h O ρ G (pol124 x y) (pol124 t μ) (speed124 t μ) ∧
      (Reduces O (pol124 x y/G) (lift124 t μ) → fifth124 t μ=0) := by
  intro x y
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨dx,dy⟩ := ratios124 co ng ne nu st tiny dt dg vg rate
  have p : Flow124 h O ρ G x t ((1/μ+t+2*t^2)/2) := ⟨div_mem mt mg,st,dx⟩
  have q : Flow124 h O ρ G y μ μ := ⟨div_mem (pow_mem mg 2) me,tiny,dy⟩
  have dp := polFlow124 h co p q
  obtain ⟨_,dk⟩ := liftFlow124 h co p q
  refine ⟨dp,?_⟩
  intro sp
  have eq := coefficient124 h tan nd scale ng mg rg dg₁ dp dk sp
  rw [lift_eq124 nu] at eq
  linear_combination 2*eq

end QSR.Integration.Ord.AxisField.Lower

