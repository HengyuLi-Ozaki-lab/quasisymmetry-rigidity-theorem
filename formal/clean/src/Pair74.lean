import Rate73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Pair74 (O : ValuationSubring K) (η N : K) (x d : ResidueField O) :=
  ∃ z ∈ intrinsic h, Reduces O (N*z) x ∧ Reduces O (N*η*δ z) d

namespace Pair74
variable {h} {M N : K} {x y d e : ResidueField O}

theorem add (a : Pair74 h O η M x d) (b : Pair74 h O η M y e) :
    Pair74 h O η M (x+y) (d+e) := by
  obtain ⟨p,mp,r,u⟩ := a
  obtain ⟨q,mq,s,v⟩ := b
  exact ⟨p+q,add_mem mp mq,by rw [mul_add];exact r.add s,by rw [map_add,mul_add];exact u.add v⟩

theorem mul (a : Pair74 h O η M x d) (b : Pair74 h O η N y e) :
    Pair74 h O η (M*N) (x*y) (x*e+y*d) := by
  obtain ⟨p,mp,r,u⟩ := a
  obtain ⟨q,mq,s,v⟩ := b
  refine ⟨p*q,mul_mem mp mq,?_,?_⟩
  · convert r.mul s using 1
    ring
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  convert (r.mul v).add (s.mul u) using 1
  ring

theorem times (a : Pair74 h O η 1 x d) (b : Pair74 h O η N y e) :
    Pair74 h O η N (x*y) (x*e+y*d) := by
  have p := a.mul b
  rwa [one_mul] at p

theorem num (n : ℕ) (a : Pair74 h O η N x d) :
    Pair74 h O η N ((n:ResidueField O)*x) (n*d) := by
  obtain ⟨p,mp,r,u⟩ := a
  have c : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  refine ⟨(n:K)*p,mul_mem (natCast_mem _ _) mp,?_,?_⟩
  · rw [mul_left_comm];exact c.mul r
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,δ.map_natCast,mul_zero,add_zero,mul_left_comm]
  exact c.mul u

theorem zero (g : Tangent69 h O η) (a : Pair74 h O η N x d) (e : x = 0) : d = 0 := by
  obtain ⟨p,mp,r,u⟩ := a
  rw [e] at r
  exact u.unique (Rate73.small g mp r)

theorem cst (co : ConstantsIn O) (v : ℂ) : Pair74 h O η 1 (putConstant co v) 0 := by
  exact ⟨_,(intrinsic h).algebraMap_mem v,by rw [one_mul];exact co.specialize v,
    by rw [Derivation.map_algebraMap,mul_zero];exact Reduces.zero O⟩

theorem fixed (a : Pair74 h O η 1 x 0) (b : Pair74 h O η 1 y 0) :
    Pair74 h O η 1 (x*y) 0 := by
  have q := a.times b
  rwa [mul_zero,mul_zero,zero_add] at q

theorem eigen (a : Pair74 h O η 1 x d) (b : Pair74 h O η M y e) {r t : ResidueField O}
    (hd : d=r*x) (he : e=t*y) : Pair74 h O η M (x*y) ((r+t)*(x*y)) := by
  rw [hd] at a
  rw [he] at b
  convert a.times b using 1
  ring
end Pair74
end QSR.Integration.Ord.AxisField.Lower
