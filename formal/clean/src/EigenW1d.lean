import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u₀ m} {O : ValuationSubring K} {η : K}
def EigW1d (h : Ready u₀ m) (O : ValuationSubring K) (η : K) (w x : ResidueField O) :=
  Pair74 h O η 1 x (w*x)

namespace EigW1d
variable {x y a b c : ResidueField O}
theorem plus (p : EigW1d h O η a x) (q : EigW1d h O η a y) :
    EigW1d h O η a (x+y) := by
  unfold EigW1d at *
  rw [mul_add]
  exact p.add q

theorem n (p : EigW1d h O η a x) (i : ℕ) : EigW1d h O η a (i*x) := by
  unfold EigW1d at *
  rw [mul_left_comm]
  exact p.num i

theorem minus (p : EigW1d h O η a x) : EigW1d h O η a (-x) := by
  unfold EigW1d at *
  rw [mul_neg]
  exact negPair74 p

theorem product (p : EigW1d h O η a x) (q : EigW1d h O η b y) (eq : a+b=c) :
    EigW1d h O η c (x*y) := by
  subst c
  unfold EigW1d at *
  exact p.eigen q rfl rfl

theorem cube (p : EigW1d h O η a x) : EigW1d h O η (3*a) (x^3) := by
  rw [show x^3 = x*x*x by ring]
  exact (p.product p rfl).product p (by ring)

theorem combine {z : ResidueField O} (p : EigW1d h O η a x) (q : EigW1d h O η b y)
    (r : EigW1d h O η c z) : EigW1d h O η (a+2*b+c) (x*y^2*z) := by
  rw [pow_two]
  exact (p.product (q.product q rfl) rfl).product r (by ring)

theorem kill (bd : ∀ z ∈ intrinsic h, η * δ z / z ∈ O)
    (p : Pair74 h O η 1 x y) (eq : x=0) : y=0 := by
  obtain ⟨z,mz,rz,rd⟩ := p
  rw [one_mul,eq] at rz
  rw [one_mul] at rd
  exact rd.unique (small_der67 bd mz rz)
end EigW1d

theorem eigDropW1d (bd : ∀ z ∈ intrinsic h, η * δ z / z ∈ O)
    {x a b c d e f : ResidueField O}
    (p0 : EigW1d h O η (x-6) a) (p1 : EigW1d h O η (x-4) b)
    (p2 : EigW1d h O η (x-2) c) (p3 : EigW1d h O η x d)
    (p4 : EigW1d h O η (x+2) e) (p5 : EigW1d h O η (x+4) f)
    (eq : a+b+c+d+e+f=0) (co : ConstantsIn O) : f=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold EigW1d at *
  have d0 := EigW1d.kill bd (((((p0.add p1).add p2).add p3).add p4).add p5) (by simpa only [Nat.cast_ofNat] using eq)
  have a0 : 2*b+4*c+6*d+8*e+10*f=0 := by
    linear_combination d0-(x+(-6))*eq
  have d1 := EigW1d.kill bd (((((p1.num 2).add (p2.num 4)).add (p3.num 6)).add (p4.num 8)).add (p5.num 10)) (by simpa only [Nat.cast_ofNat] using a0)
  simp only [Nat.cast_ofNat] at d1
  have a1 : 8*c+24*d+48*e+80*f=0 := by
    linear_combination d1-(x+(-4))*a0
  have d2 := EigW1d.kill bd ((((p2.num 8).add (p3.num 24)).add (p4.num 48)).add (p5.num 80)) (by simpa only [Nat.cast_ofNat] using a1)
  simp only [Nat.cast_ofNat] at d2
  have a2 : 48*d+192*e+480*f=0 := by
    linear_combination d2-(x+(-2))*a1
  have d3 := EigW1d.kill bd (((p3.num 48).add (p4.num 192)).add (p5.num 480)) (by simpa only [Nat.cast_ofNat] using a2)
  simp only [Nat.cast_ofNat] at d3
  have a3 : 384*e+1920*f=0 := by
    linear_combination d3-(x+(0))*a2
  have d4 := EigW1d.kill bd ((p4.num 384).add (p5.num 1920)) (by simpa only [Nat.cast_ofNat] using a3)
  simp only [Nat.cast_ofNat] at d4
  have a4 : 3840*f=0 := by
    linear_combination d4-(x+(2))*a3
  exact (mul_eq_zero.mp a4).resolve_left (by norm_num)

end QSR.Integration.Ord.AxisField.Lower
