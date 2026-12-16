import ResponseW1f
import NearW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {E I : IntermediateField ℂ K}
variable {x s y z t u C a b k j : K}

theorem liftJetsW1f (lg : ∀ v ∈ I, s * δ v / v ∈ O)
    (my : y∈I) (mz : z∈I) {Y Z T : K} (mY : Y∈I) (mZ : Z∈I)
    (oy : y∈O) (oz : z∈O) (ot : t∈O) (oY : Y∈O) (oZ : Z∈O) (oT : T∈O)
    (dy : Df s y=y+z-2*y^2) (dz : Df s z=2*z+t-3*y*z)
    (dY : Df s Y=Y+Z-2*Y^2) (dZ : Df s Z=2*Z+T-3*Y*Z)
    (sy : Reduces O (y-Y) 0) :
    NearW1f O y Y ∧ NearW1f O z Z ∧ NearW1f O t T := by
  have py : NearW1f O y Y := ⟨oy,oY,sy⟩
  have two : NearW1f O 2 2 := NearW1f.same (natCast_mem O.toSubring 2)
  have three : NearW1f O 3 3 := NearW1f.same (natCast_mem O.toSubring 3)
  have sy' : Reduces O (Df s (y-Y)) 0 := small_der67 (D:=δ) lg (sub_mem my mY) sy
  rw [dsub1f,dy,dY] at sy'
  have pz : NearW1f O z Z := by
    refine ⟨oz,oZ,?_⟩
    convert ssubW1f sy' (py.sub (two.mul (py.pow 2))).d using 1
    ring
  have sz' : Reduces O (Df s (z-Z)) 0 := small_der67 (D:=δ) lg (sub_mem mz mZ) pz.d
  rw [dsub1f,dz,dZ] at sz'
  refine ⟨py,pz,ot,oT,?_⟩
  convert ssubW1f sz' ((two.mul pz).sub ((three.mul py).mul pz)).d using 1
  ring

theorem memW1f (ma : a∈E) (mb : b∈E) (mk : k∈E) (mj : j∈E) (mu : u∈E) (mc : C∈E) :
    Af1 a k u C ∈ E ∧ Ff1 a (a*j*k^2) ((a*j^2+b)*k^4) u C ∈ E ∧
    yf1 u C ∈ E ∧ zf1 u C ∈ E ∧ tf1 u C ∈ E ∧ u^2/4*C ∈ E ∧
    4*k*(4+u^2)∈E ∧ 9/2*a*u*C∈E := by
  have m1 : (1:K)∈E := E.one_mem
  have m2 : (2:K)∈E := natCast_mem E 2
  have m3 : (3:K)∈E := natCast_mem E 3
  have m4 : (4:K)∈E := natCast_mem E 4
  have m5 : (5:K)∈E := natCast_mem E 5
  have m8 : (8:K)∈E := natCast_mem E 8
  have m9 : (9:K)∈E := natCast_mem E 9
  have m72 : (72:K)∈E := natCast_mem E 72
  unfold Af1 Ff1 yf1 zf1 tf1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    repeat' first | assumption | apply mul_mem | apply div_mem | apply add_mem |
      apply neg_mem | apply sub_mem | apply inv_mem | apply pow_mem

end QSR.Integration.Ord.AxisField.Lower
