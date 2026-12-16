import JetGy
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}

theorem constant (p : Reader h O s α D q ν b g) (v : ℂ) :
    p.Jet (c v) v 0 0 0 := by
  refine ⟨(intrinsic h).algebraMap_mem _,?_,p.const_zero v⟩
  unfold approx
  rw [sub_self,show c 0=0 from map_zero _,zero_mul,sub_zero,zero_div,map_zero]
  exact Reduces.zero O

theorem numeral (p : Reader h O s α D q ν b g) (n : ℕ) :
    p.Jet n n 0 0 0 := by simpa only [c,map_natCast] using p.constant (n:ℂ)

theorem param (p : Reader h O s α D q ν b g) :
    p.Jet s 0 1 0 0 := by
  refine ⟨p.clock.ms,?_,p.rs⟩
  unfold approx
  rw [show c 0=0 from map_zero _,show c 1=1 from map_one _,sub_zero,one_mul,
    sub_self,zero_div,map_zero]
  exact Reduces.zero O

theorem Jet.neg (e : p.Jet x x₀ x₁ xq xν) :
    p.Jet (-x) (-x₀) (-x₁) (-xq) (-xν) := by
  refine ⟨neg_mem e.mem,?_,by rw [map_neg,e.high]⟩
  have r : Reduces O ((x-c x₀-c x₁*s)/α) (putConstant p.clock.co xq) := e.pre
  unfold approx c
  rw [map_neg,map_neg,map_neg]
  convert r.neg using 1
  unfold c
  ring

theorem Jet.add (e : p.Jet x x₀ x₁ xq xν) (f : p.Jet y y₀ y₁ yq yν) :
    p.Jet (x+y) (x₀+y₀) (x₁+y₁) (xq+yq) (xν+yν) := by
  refine ⟨add_mem e.mem f.mem,?_,by rw [map_add,e.high,f.high]⟩
  have r := Reduces.add e.pre f.pre
  unfold approx c
  rw [map_add,map_add,map_add]
  convert r using 1
  unfold c
  ring

theorem Jet.sub (e : p.Jet x x₀ x₁ xq xν) (f : p.Jet y y₀ y₁ yq yν) :
    p.Jet (x-y) (x₀-y₀) (x₁-y₁) (xq-yq) (xν-yν) := by
  simpa only [sub_eq_add_neg] using e.add f.neg

theorem Jet.mul (e : p.Jet x x₀ x₁ xq xν) (f : p.Jet y y₀ y₁ yq yν) :
    p.Jet (x*y) (x₀*y₀) (x₁*y₀+x₀*y₁) (xq*y₀+x₀*yq)
      (xν*y₀+x₀*yν+b*(x₁*yq+xq*y₁)+g*(xq*yq)) := by
  refine ⟨mul_mem e.mem f.mem,?_,?_⟩
  · have r := ((Reduces.mul e.pre f.pre.reduce).add ((p.clock.co.specialize x₀).mul f.pre)).add
      (smulW1f f.pre.small (p.clock.co x₁))
    unfold approx c
    rw [map_mul,map_add,map_mul,map_mul,map_add,map_mul,map_mul]
    rw [add_zero] at r
    convert r using 1
    unfold c
    ring
  · have id : x*y = c y₀*x + c x₀*y - c (x₀*y₀) + (x-c x₀)*(y-c y₀) := by
      simp only [c,map_mul]
      ring
    rw [id,map_add,map_sub,map_add,p.scale,p.scale,p.const_zero,e.high,f.high,e.pre.pair f.pre]
    ring

theorem Jet.euler (e : p.Jet x x₀ x₁ xq xν) :
    p.Jet (s*D x) 0 x₁ (q*xq) (ν*xν) := by
  refine ⟨mul_mem p.clock.ms (p.clock.closed _ e.mem),?_,by rw [p.kill e.mem,e.high]⟩
  let z := (x-c x₀-c x₁*s)/α
  have mz : z∈intrinsic h := div_mem (sub_mem (sub_mem e.mem ((intrinsic h).algebraMap_mem _))
    (mul_mem ((intrinsic h).algebraMap_mem _) p.clock.ms)) p.ma
  have dz := p.clock.still z mz (as_member e.pre)
  have id : s*D z + (s*D α/α)*z = (s*D x-c x₁*s)/α := by
    unfold z c
    rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,map_sub,map_sub,
      Derivation.map_algebraMap,Derivation.leibniz,Derivation.map_algebraMap,p.clock.ds]
    simp only [smul_eq_mul]
    ring
  have hit := dz.add (p.rate.mul e.pre)
  rw [zero_add,←map_mul] at hit
  unfold approx
  rw [show c 0=0 from map_zero _,sub_zero,←id]
  exact hit

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
