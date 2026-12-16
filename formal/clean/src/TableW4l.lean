import PieceW4l
import SpeedW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K}

theorem unitD (sys : Drift4d.System O M r σ) : σ 10≠0 ∧ (σ 10)⁻¹∈O := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ny,_,_,hd,_⟩ := sys
  exact ⟨hd.nonzero ny,as_member (hd.inv ny)⟩

theorem scaledSlots (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ) :
    ∀ j, usable j → σ j ∈ scaledRing σ := by
  have ng := c.gv.nonzero (neg_ne_zero.mpr one_ne_zero)
  exact fun j hj => incR (unitD sys).1 ((inside fr c.ng ng).slots j hj)

theorem scaledNext (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ) :
    let j := σ 9*σ 10
    let S := scaledRing σ
    let I := Next S (σ 9) (base σ)
    I (Drift4d.D r (xi.eval σ/j)) ∧ I (Drift4d.D r (zc.eval σ/j)+xi.eval σ/j) ∧
      I (Drift4d.D r (pc.eval σ/j)) := by
  have nd := (unitD sys).1
  have ng := c.gv.nonzero (neg_ne_zero.mpr one_ne_zero)
  have b := inside fr c.ng ng
  have eq : Drift4d.D r (σ 9*σ 10) = -(σ 9*σ 10) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e,_⟩ := sys
    exact e
  exact trueSpeeds sys.1 eq c.ng nd (gen σ 2) (show (σ 1)⁻¹∈scaledRing σ from gen σ 5)
    ng rfl (gen σ 6) (gen σ 7) (gen σ 8) (liftedSpeeds b c.sq c.ng nd ng)

theorem scaledTable (c : Base139 O σ) (fr : FixedSlots σ) (mi : ∀ j, σ j∈M)
    (lim : Limits140 O σ) (sys : Drift4d.System O M r σ) :
    Table O M r σ (scaledRing σ) := by
  let S := scaledRing σ
  have bas := measuredTable c fr mi lim sys
  obtain ⟨nd,hd⟩ := unitD sys
  have gd := incR nd
  refine ⟨⟨9,scaledRoots σ,rfl,?_⟩,gd bas.ma,gd bas.me,gd bas.my,gd bas.mw,
    gd bas.mc,gd bas.md,gd bas.mp⟩
  obtain ⟨dx,dz,dp⟩ := scaledNext c fr sys
  have mx : xi.eval σ/(σ 9*σ 10)∈S := gen σ 6
  have mz : zc.eval σ/(σ 9*σ 10)∈S := gen σ 7
  have mp : pc.eval σ/(σ 9*σ 10)∈S := gen σ 8
  have lx := Layer.steady (r:=r) (gd bas.ma) (gd bas.me) mx dx
  have lp := Layer.steady (r:=r) (gd bas.ma) (gd bas.me) mp dp
  have lz : Layer S r (σ 9) (base σ) (zc.eval σ/(σ 9*σ 10)) := by
    apply Layer.back mz (le_refl 0)
    rw [hop,Int.cast_zero,zero_mul,sub_zero]
    simpa only [add_neg_cancel_right] using (Layer.term (r:=r) (gd bas.ma) (gd bas.me) dz).add lx.neg
  have mem (x : K) (h : x∈chartRing σ) : x∈M ∧ x∈O ∧ Layer S r (σ 9) (base σ) x := by
    obtain ⟨l,o,z⟩ := bas.seeds.all sys.2.2.1.co x h
    exact ⟨l,o,z.mono gd⟩
  have k {x : K} (p : x/σ 9∈chartRing σ) (u : Layer S r (σ 9) (base σ) (x/(σ 9*σ 10))) :
      x/(σ 9*σ 10)∈M ∧ x/(σ 9*σ 10)∈O ∧ Layer S r (σ 9) (base σ) (x/(σ 9*σ 10)) := by
    obtain ⟨m,t,_⟩ := mem _ p
    refine ⟨?_,?_,u⟩
    · rw [←div_div];exact div_mem m (mi 10)
    · rw [←div_div,div_eq_mul_inv _ (σ 10)];exact O.mul_mem _ _ t hd
  intro j
  fin_cases j
  · exact mem (σ 9) (root σ 0)
  · exact mem (base σ) (root σ 1)
  · exact mem (σ 10) (root σ 2)
  · exact mem (σ 11) (root σ 3)
  · exact mem (σ 1) (root σ 4)
  · exact mem ((σ 1)⁻¹) (root σ 5)
  · exact k (x:=xi.eval σ) (root σ 6) lx
  · exact k (x:=zc.eval σ) (root σ 7) lz
  · exact k (x:=pc.eval σ) (root σ 8) lp


end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

