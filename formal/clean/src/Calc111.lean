import Inner111
import RateCubic111
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {ρ E T V U F L G N σ : K} {e t g : ResidueField O}
variable {C : K}
variable {d : ResidueField O}

theorem drift111 (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (s : Seed110 O ρ E T V U F L G σ e t g) (j : Jets110 O ρ E T V U F L G σ e t g)
    (c : Center110 O ρ E T V U F L G N σ e t g)
    (mt : T ∈ intrinsic h) (mn : N ∈ intrinsic h)
    (mp : (V+2*T+U+G)/E ∈ intrinsic h) :
    Reduces O ((ρ*δ ((V+2*T+U+G)/E)+N-1)/σ) (t+e) := by
  have q := c.p.sub s.st
  rw [← sub_div,sub_self] at q
  have d0 := rate105 h tan nd scale (sub_mem (sub_mem mp mn) mt) q
  rw [map_sub,map_sub] at d0
  convert (d0.add c.dn).add j.dt using 1 <;> ring

theorem carry111 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (s : Seed110 O ρ E T V U F L G σ e t g) (j : Jets110 O ρ E T V U F L G σ e t g)
    (c : Center110 O ρ E T V U F L G N σ e t g)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h) (mn : N ∈ intrinsic h)
    {y : K} (my : y ∈ intrinsic h) (sy : Reduces O ((y-2*N+1)/σ) (-2*t+4*e)) :
    Reduces O ((ρ*δ y+2*(N-1))/σ) (-2*t+6*e) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have q : Reduces O ((y-2*N+1+2*T-2*E)/σ) 0 := by
    convert (sy.add (two.mul s.st)).sub (two.mul s.se) using 1 <;> ring
  have d0 := rate105 h tan nd scale (sub_mem (add_mem (add_mem
    (sub_mem my (mul_mem m2 mn)) (one_mem _)) (mul_mem m2 mt)) (mul_mem m2 me)) q
  have d1 : δ 1 = 0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
  have d2 : δ 2 = 0 := derivative_numeral δ 2
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d1,d2] at d0
  convert ((d0.add (two.mul c.dn)).sub (two.mul j.dt)).add (two.mul j.de) using 1 <;> ring

theorem vanish111 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (s : Seed110 O ρ E T V U F L G σ e t g) (j : Jets110 O ρ E T V U F L G σ e t g)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (sq : Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t+26*e)) : e=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dq := rateCubic111 co s j sq
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have a : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
  have b : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have c : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have eq : Reduces O ((G*T*(G+2*T)/E+11*G+32*T-13*E)/σ) 0 := by
    convert ((sq.add (a.mul s.sg)).add (b.mul s.st)).sub (c.mul s.se) using 1 <;> ring
  have mm := div_mem (mul_mem (mul_mem mg mt) (add_mem mg (mul_mem m2 mt))) me
  have small := rate105 h tan nd scale (sub_mem (add_mem (add_mem mm
    (mul_mem (show (11:K) ∈ intrinsic h from natCast_mem _ 11) mg))
      (mul_mem (show (32:K) ∈ intrinsic h from natCast_mem _ 32) mt))
      (mul_mem (show (13:K) ∈ intrinsic h from natCast_mem _ 13) me)) eq
  have eq1 : -11*g-32*t+26*e+11*g+32*(t+e)-13*(4*e)=0 := by
    apply (((dq.add (a.mul j.dg)).add (b.mul j.dt)).sub (c.mul j.de)).unique
    simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,
      show δ 11=0 from derivative_numeral δ 11,
      show δ 32=0 from derivative_numeral δ 32,
      show δ 13=0 from derivative_numeral δ 13] at small
    convert small using 1
    ring
  linear_combination eq1/6

end QSR.Integration.Ord.AxisField.Lower

