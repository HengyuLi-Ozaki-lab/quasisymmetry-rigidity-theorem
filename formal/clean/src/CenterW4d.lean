import EquationW4d
import CheckPiecesW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {r t x z p A U V T H : K} {O : ValuationSubring K} {σ : ℕ → K}

theorem onAxis (c : Base139 O σ) (lim : Limits140 O σ)
    {f a b v e : Form65} (ok : exact133 (sub f (parts a b v e)) = true) :
    f.eval σ / σ 9 ∈ O := by
  have eq := exact_spec133 c.sq _ ok
  rw [read_sub] at eq
  rw [sub_eq_zero.mp eq]
  change (σ 9*a.eval σ+(coreX140.eval σ*b.eval σ+
    (coreV140.eval σ*v.eval σ+coreB140.eval σ*e.eval σ)))/σ 9 ∈ O
  rw [add_div,add_div,add_div,mul_div_cancel_left₀ _ c.ng,
    mul_div_right_comm,mul_div_right_comm (coreV140.eval σ),mul_div_right_comm (coreB140.eval σ)]
  exact O.add_mem _ _ (member131 c.mem _) (O.add_mem _ _
    (O.mul_mem _ _ lim.1 (member131 c.mem _)) (O.add_mem _ _
      (O.mul_mem _ _ lim.2.1 (member131 c.mem _))
      (O.mul_mem _ _ lim.2.2.1 (member131 c.mem _))))

theorem shifted (c : Base139 O σ) (lim : Limits140 O σ) :
    xi.eval σ / σ 9 ∈ O ∧ zc.eval σ / σ 9 ∈ O ∧ pc.eval σ / σ 9 ∈ O ∧
    corrX.eval σ / σ 9 ∈ O ∧ corrZ.eval σ / σ 9 ∈ O ∧ corrP.eval σ / σ 9 ∈ O := by
  refine ⟨?_,?_,lim.2.2.2.1,onAxis c lim matchX,onAxis c lim matchZ,onAxis c lim matchP⟩
  · change σ 1*(coreX140.eval σ+coreV140.eval σ)/σ 9 ∈ O
    rw [mul_div_assoc,add_div]
    exact O.mul_mem _ _ (c.mem 1) (O.add_mem _ _ lim.1 lim.2.1)
  · change σ 1*coreX140.eval σ/σ 9 ∈ O
    rw [mul_div_assoc]
    exact O.mul_mem _ _ (c.mem 1) lim.1

theorem vanish (a : Reduces O A 0) (na : A ≠ 0) (m : x/A ∈ O) : Reduces O x 0 := by
  have h := a.mul (Reduces.self (⟨_,m⟩ : O))
  change Reduces O (A*(x/A)) _ at h
  rwa [mul_div_cancel₀ _ na,zero_mul] at h

structure Center (O : ValuationSubring K) (r x z p : K) : Prop where
  hx : Reduces O x 0
  hz : Reduces O z 0
  hp : Reduces O p 0
  a : Reduces O (first z) 2
  b : Reduces O (second z p) 1
  l : Reduces O (left r x z p) (-5)
  d : Reduces O (right r x z p) (-2)
  det1 : Reduces O (det r x z p) 1

theorem Field.center (h : Field r t x z p U V T H) (co : ConstantsIn O)
    (xt : Reduces O x 0) (zt : Reduces O z 0) (pt : Reduces O p 0)
    (tt : Reduces O t 0) (mv : V ∈ O) (mt : T ∈ O) : Center O r x z p := by
  have one := Reduces.one O
  have two : Reduces O 2 2 := by simpa using coef136 co 2
  have three : Reduces O 3 3 := by simpa using coef136 co 3
  have a : Reduces O (first z) 2 := by simpa [first] using two.add zt
  have b : Reduces O (second z p) 1 := by simpa [second] using (one.add zt).sub pt
  have c : Reduces O (Xcoef x z p) 2 := by
    simpa [Xcoef] using ((two.add (three.mul pt)).add (two.mul zt)).add xt
  have d : Reduces O (Zcoef x z p) 2 := by
    simpa [Zcoef] using ((two.add (two.mul pt)).add (two.mul zt)).add xt
  have f : Reduces O (D r z) 0 := by
    rw [h.dz]
    simpa using (xt.add (zt.mul ((one.add pt).add zt))).neg.add (tt.mul (Reduces.self (⟨_,mv⟩ : O)))
  have g : Reduces O (D r p) 0 := by
    rw [h.dp]
    simpa using ((((one.add pt).add zt).add xt).neg.mul pt).add (tt.mul (Reduces.self (⟨_,mt⟩ : O)))
  have l : Reduces O (left r x z p) (-5) := by
    convert (f.sub (a.mul c)).sub b using 1
    norm_num
  have u : Reduces O (right r x z p) (-2) := by
    convert (f.sub g).sub (b.mul d) using 1
    norm_num
  refine ⟨xt,zt,pt,a,b,l,u,?_⟩
  convert (a.mul u).sub (b.mul l) using 1
  norm_num

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

