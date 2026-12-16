import Flow124
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {ρ G x y : K} {t μ a b : ResidueField O}

noncomputable def lift124 {F : Type*} [Field F] (x y : F) : F :=
  49+108*x-y*(90+852*x+2180*x^2+1704*x^3)-
    y^2*(14*x+79*x^2+148*x^3+92*x^4)

theorem lift_eq124 {F : Type*} [Field F] [CharZero F] {t μ : F} (n : μ ≠ 0) :
    lift124 t μ = speed124 t μ-fifth124 t μ/2 := by
  unfold lift124 speed124 fifth124
  field_simp
  ring

theorem liftFlow124 (co : ConstantsIn O)
    (p : Flow124 h O ρ G x t a) (q : Flow124 h O ρ G y μ b) :
    ∃ d, Flow124 h O ρ G (lift124 x y) (lift124 t μ) d := by
  have n := nat124 h co ρ G
  have f := (n 90).add (p.mul ((n 852).add (p.mul ((n 2180).add ((n 1704).mul p)))))
  have g := p.mul ((n 14).add (p.mul ((n 79).add (p.mul ((n 148).add ((n 92).mul p))))))
  have u := (n 49).add ((n 108).mul p)
  have v := q.mul (f.add (q.mul g))
  norm_num only [Nat.cast_ofNat] at u v
  have sub {z z' : K} {r r' d d' : ResidueField O} (l : Flow124 h O ρ G z r d)
      (r₁ : Flow124 h O ρ G z' r' d') : Flow124 h O ρ G (z-z') (r-r') (d-d') := by
    refine ⟨sub_mem l.mem r₁.mem,l.red.sub r₁.red,?_⟩
    rw [map_sub]
    convert l.der.sub r₁.der using 1
    ring
  have ex {z : K} {r d : ResidueField O} (l : Flow124 h O ρ G z r d) :
      ∃ d, Flow124 h O ρ G z r d := ⟨d,l⟩
  unfold lift124
  convert ex (sub u v) using 3 <;> ring

end QSR.Integration.Ord.AxisField.Lower

