import SpecialAE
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
namespace ConstAE
open FaceZ





variable [Algebra ℂ (ResidueField O)] [CharZero (ResidueField O)]
    {M : IntermediateField ℂ K} {w y ν x d : ResidueField O}

theorem specialY
    (const : ∀ z:ℂ, DiffPair68 M δ O (algebraMap ℂ (ResidueField O) z) 0)
    (reg : ∀ z ∈ M, δ z/z ∈ O) (s A B C E : ℂ) (ns : s≠0)
    (tr : Transcendental ℂ w)
    (hw : DiffPair68 M δ O w (-algebraMap ℂ (ResidueField O) s-w^2))
    (hy : DiffPair68 M δ O y ν)
    (dy : 4*ν= -16*w*y+20*algebraMap ℂ (ResidueField O) s-35*w^2-y^2)
    (quad : y^2=algebraMap ℂ (ResidueField O) A+algebraMap ℂ (ResidueField O) B*w+algebraMap ℂ (ResidueField O) C*w^2+algebraMap ℂ (ResidueField O) E*w^3) :
    y= -5*w := by
  have e := (hy.square.sub ((((const A).add ((const B).mul hw)).add
    ((const C).mul hw.square)).add ((const E).mul hw.cube))).vanish reg (sub_eq_zero.mpr quad)
  obtain ⟨i,j,line⟩ := polynomial tr s A B C E quad (by linear_combination 2*e-y*dy)
  have v := (hy.sub ((const i).add ((const j).mul hw))).vanish reg (sub_eq_zero.mpr line)
  rw [line] at dy
  have p : algebraMap ℂ (ResidueField O) (-35-12*j-j^2)*w^2+algebraMap ℂ (ResidueField O) (-(16+2*j)*i)*w+
      algebraMap ℂ (ResidueField O) ((20+4*j)*s-i^2)=0 := by
    simp only [map_mul,map_add,map_neg,map_pow,map_sub,map_ofNat]
    linear_combination 4*v-dy
  obtain ⟨a,b,c⟩ := quadTransN1r tr p
  have nj : -(16+2*j)≠0 := by
    intro h
    have q : j= -8 := by linear_combination -h/2
    rw [q] at a
    norm_num at a
  have ni := (mul_eq_zero.mp b).resolve_left nj
  rw [ni,zero_pow (by decide : 2≠0),sub_zero] at c
  have t := (mul_eq_zero.mp c).resolve_right ns
  have h : j= -5 := by linear_combination t/4
  rw [line,ni,h,map_zero,zero_add,map_neg,map_ofNat]

theorem specialX
    (const : ∀ z:ℂ, DiffPair68 M δ O (algebraMap ℂ (ResidueField O) z) 0)
    (reg : ∀ z ∈ M, δ z/z ∈ O) (s A B C E : ℂ) (ns : s≠0)
    (tr : Transcendental ℂ w)
    (hw : DiffPair68 M δ O w (-algebraMap ℂ (ResidueField O) s-w^2))
    (hx : DiffPair68 M δ O x d)
    (h : 2*d+6*x^2-9*w*x+2*algebraMap ℂ (ResidueField O) s+5*w^2=0)
    (quad : (12*x-17*w)^2=algebraMap ℂ (ResidueField O) A+algebraMap ℂ (ResidueField O) B*w+algebraMap ℂ (ResidueField O) C*w^2+algebraMap ℂ (ResidueField O) E*w^3) :
    x=w := by
  have i := DiffPair68.num M δ O
  have v := ((i 12).mul hx).sub ((i 17).mul hw)
  simp only [Nat.cast_ofNat] at v
  have t := specialY const reg s A B C E ns tr hw v (by linear_combination 24*h) quad
  linear_combination t/12

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
