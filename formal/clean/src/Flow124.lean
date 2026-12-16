import Assembly123
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

/-- Value and directional derivative at the same pole. -/
structure Flow124 (O : ValuationSubring K) (ρ G z : K) (r d : ResidueField O) : Prop where
  mem : z ∈ intrinsic h
  red : Reduces O z r
  der : Reduces O (ρ*δ z/G) d

variable {h} {ρ G x y : K} {u v a b : ResidueField O}

theorem Flow124.add (p : Flow124 h O ρ G x u a) (q : Flow124 h O ρ G y v b) :
    Flow124 h O ρ G (x+y) (u+v) (a+b) := by
  refine ⟨add_mem p.mem q.mem,p.red.add q.red,?_⟩
  rw [map_add]
  convert p.der.add q.der using 1
  ring

theorem Flow124.mul (p : Flow124 h O ρ G x u a) (q : Flow124 h O ρ G y v b) :
    Flow124 h O ρ G (x*y) (u*v) (a*v+u*b) := by
  refine ⟨mul_mem p.mem q.mem,p.red.mul q.red,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  convert (p.der.mul q.red).add (p.red.mul q.der) using 1
  ring

variable (h)
theorem nat124 (co : ConstantsIn O) (ρ G : K) (n : ℕ) :
    Flow124 h O ρ G (n:K) n 0 := by
  refine ⟨natCast_mem _ n,?_,?_⟩
  · simpa only [map_natCast] using co.specialize (n:ℂ)
  · rw [δ.map_natCast,mul_zero,zero_div]
    exact Reduces.zero O

noncomputable def pol124 {F : Type*} [Field F] (x y : F) : F :=
  6+y*(45+268*x+316*x^2)+y^2*(7*x+24*x^2+20*x^3)

noncomputable def speed124 {F : Type*} [Field F] (x y : F) : F :=
  ((1/y+x+2*x^2)/2)*(y*(268+632*x)+y^2*(7+48*x+60*x^2))+
    y*(45+268*x+316*x^2+2*y*(7*x+24*x^2+20*x^3))

noncomputable def fifth124 {F : Type*} [Field F] (x y : F) : F :=
  170+416*x+y*(277+2556*x+6220*x^2+4672*x^3)+
    y^2*(63*x+316*x^2+532*x^3+304*x^4)

theorem polFlow124 (co : ConstantsIn O)
    (p : Flow124 h O ρ G x u ((1/v+u+2*u^2)/2)) (q : Flow124 h O ρ G y v v) :
    Flow124 h O ρ G (pol124 x y) (pol124 u v) (speed124 u v) := by
  have n := nat124 h co ρ G
  have f := (n 45).add (p.mul ((n 268).add ((n 316).mul p)))
  have g := p.mul ((n 7).add (p.mul ((n 24).add ((n 20).mul p))))
  have z := (n 6).add (q.mul (f.add (q.mul g)))
  norm_num only [Nat.cast_ofNat] at z
  unfold pol124 speed124
  convert z using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

