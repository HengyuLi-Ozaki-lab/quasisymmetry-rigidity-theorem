import Read1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {η x y dx dy : K} {a b r s : ResidueField O}

structure Lift (h : Ready u m) (O : ValuationSubring K) (η x dx : K)
    (a r : ResidueField O) : Prop where
  src : x∈intrinsic h
  ref : Reduces O x a
  err : Reduces O (k h^2*(η*δ x-dx)) r

theorem Lift.add (p : Lift h O η x dx a r) (q : Lift h O η y dy b s) :
    Lift h O η (x+y) (dx+dy) (a+b) (r+s) := by
  refine ⟨add_mem p.src q.src,p.ref.add q.ref,?_⟩
  convert p.err.add q.err using 1
  rw [map_add]
  ring

theorem Lift.sub (p : Lift h O η x dx a r) (q : Lift h O η y dy b s) :
    Lift h O η (x-y) (dx-dy) (a-b) (r-s) := by
  refine ⟨sub_mem p.src q.src,p.ref.sub q.ref,?_⟩
  convert p.err.sub q.err using 1
  rw [map_sub]
  ring

theorem Lift.neg (p : Lift h O η x dx a r) :
    Lift h O η (-x) (-dx) (-a) (-r) := by
  refine ⟨neg_mem p.src,p.ref.neg,?_⟩
  convert p.err.neg using 1
  rw [map_neg]
  ring

theorem Lift.mul (p : Lift h O η x dx a r) (q : Lift h O η y dy b s) :
    Lift h O η (x*y) (x*dy+y*dx) (a*b) (a*s+b*r) := by
  refine ⟨mul_mem p.src q.src,p.ref.mul q.ref,?_⟩
  convert (p.ref.mul q.err).add (q.ref.mul p.err) using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem Lift.sq (p : Lift h O η x dx a r) :
    Lift h O η (x^2) (2*x*dx) (a^2) (2*a*r) := by
  convert p.mul p using 1 <;> ring

theorem Lift.scale {v : K} (p : Lift h O 1 x dx a r) (q : Reduces O v b) :
    Lift h O v x (v*dx) a (b*r) := by
  refine ⟨p.src,p.ref,?_⟩
  convert q.mul p.err using 1
  ring

theorem Lift.cst (h : Ready u m) (co : ConstantsIn O) (η : K) (z : ℂ) :
    Lift h O η (algebraMap ℂ K z) 0 (putConstant co z) 0 :=
  ⟨(intrinsic h).algebraMap_mem _,co.specialize z,by
    rw [Derivation.map_algebraMap,mul_zero,sub_zero,mul_zero];exact Reduces.zero O⟩

theorem Lift.lit (h : Ready u m) (co : ConstantsIn O) (η : K) (n : ℕ) [n.AtLeastTwo] :
    Lift h O η (OfNat.ofNat n) 0 (OfNat.ofNat n) 0 := by
  simpa only [map_natCast] using Lift.cst h co η (n:ℂ)

theorem Lift.transport (g : LogW1e h O η)
    (p : Lift h O η x dx a r) {q d l : ResidueField O}
    (px : Reduces O (k h^2*x) q) (ex : Pair74 h O η 1 q d)
    (rate : Reduces O (2*η*X h) l) :
    Reduces O (k h^2*dx) (d-l*q-r) := by
  have mem := mul_mem (inK h) p.src
  have a := ex
  obtain ⟨y,iy,ry,dy⟩ := a
  rw [one_mul] at ry dy
  have w := px.sub ry
  rw [sub_self] at w
  have small : Reduces O (η*δ (k h^2*x-y)) 0 := by
    have u := g _ (sub_mem mem iy)
    by_cases z : k h^2*x-y=0
    · rw [z,map_zero,mul_zero];exact Reduces.zero O
    convert smulW1f w u using 1
    rw [mul_div_cancel₀ _ z]
  have pp : Reduces O (η*δ (k h^2*x)) d := by
    have f := small.add dy
    rwa [map_sub,mul_sub,sub_add_cancel,zero_add] at f
  convert (pp.sub (rate.mul px)).sub p.err using 1
  rw [Derivation.leibniz,powerK,smul_eq_mul,smul_eq_mul]
  ring

theorem Lift.unit (g : TangentT1 h O) (p : Lift h O 1 x dx a r) {q d w : ResidueField O}
    (px : Reduces O (k h^2*x) q) (ex : Pair74 h O 1 1 q d)
    (rx : Reduces O (X h) w) :
    Reduces O (k h^2*dx) (d-2*w*q-r) := by
  refine Lift.transport g.2.2.1 p px ex ?_
  rw [mul_one]
  simpa only [Nat.cast_ofNat] using (num O 2).mul rx

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
