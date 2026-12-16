import MoveAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


open CrossAJ

theorem collect {xx1 xx2 xx3 yy2 yy3 uu vv : K} {u v : ResidueField O}
    (ne : η≠0) (re : Reduces O η 0)
    (ru : Reduces O uu u) (rv : Reduces O vv v)
    (rp : Reduces O xx1 (-u*v)) (rd : Reduces O xx2 (2*u*v-v^2))
    (rf : Reduces O xx3 (-2*u^2*v^2+u*v^3-4*u*v+6*v^2))
    (rh : Reduces O yy2 (-u*v^2-2*v)) (rg : Reduces O yy3 (8*u*v^2-v^3+4*v)) :
    ∃ (ρ : K) (A R D H F G E : ResidueField O),
    Reduces O (ρ*(2*uu^2+4*uu*vv+vv^2-2)) R ∧
    Lin O ρ η 0 0 E ∧
    Lin O ρ xx1 (-uu*vv) (-u*v) A ∧
    Lin O ρ xx2 (2*uu*vv - vv^2) (2*u*v - v^2) D ∧
    Lin O ρ xx3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-2*u^2*v^2 + u*v^3 - 4*u*v + 6*v^2) F ∧
    Lin O ρ yy2 (-uu*vv^2 - 2*vv) (-u*v^2 - 2*v) H ∧
    Lin O ρ yy3 (8*uu*vv^2 - vv^3 + 4*vv) (8*u*v^2 - v^3 + 4*v) G ∧
    (A=0 → R=0 → D=0 → H=0 → F=0 → G=0 → E=0 → False) := by
  obtain ⟨ρ,A,R,D,H,F,G,J,E,rA,rR,rD,rH,rF,rG,rJ,rE,bad⟩ :=
    CrossAJ.select (O:=O)
      (x0:=xx1-(-uu*vv)) (x1:=2*uu^2+4*uu*vv+vv^2-2)
      (x2:=xx2-(2*uu*vv-vv^2)) (x3:=yy2-(-uu*vv^2-2*vv))
      (x4:=xx3-(-2*uu^2*vv^2+uu*vv^3-4*uu*vv+6*vv^2))
      (x5:=yy3-(8*uu*vv^2-vv^3+4*vv)) (x6:=η) ne
  have n2 := (num O ρ 2).actual
  have n4 := (num O ρ 4).actual
  have n6 := (num O ρ 6).actual
  have n8 := (num O ρ 8).actual
  simp only [Nat.cast_ofNat] at n2 n4 n6 n8
  refine ⟨ρ,A,R,D,H,F,G,E,rR,⟨re,Reduces.zero O,by rwa [sub_zero]⟩,⟨rp,ru.neg.mul rv,rA⟩,
    ⟨rd,((n2.mul ru).mul rv).sub (rv.pow 2),rD⟩,⟨rf,?_,rF⟩,⟨rh,?_,rH⟩,⟨rg,?_,rG⟩,?_⟩
  · exact ((((n2.neg.mul (ru.pow 2)).mul (rv.pow 2)).add (ru.mul (rv.pow 3))).sub
      ((n4.mul ru).mul rv)).add (n6.mul (rv.pow 2))
  · exact (ru.neg.mul (rv.pow 2)).sub (n2.mul rv)
  · exact (((n8.mul ru).mul (rv.pow 2)).sub (rv.pow 3)).add (n4.mul rv)
  · exact fun a r d h f g e => bad a r d h f g ((rJ.unique rE).trans e) e

end QSR.Integration.Ord.AxisField.Lower.CrossAM
