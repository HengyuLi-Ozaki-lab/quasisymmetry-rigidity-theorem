import DerivativeAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

variable {T W L j : K} {l j₀ i : ResidueField O}

noncomputable section


theorem forcing (co : ConstantsIn O) (g : Tangent69 h O η) (nr : r≠0)
    (sm : Reduces O (η/r) 0) (d : Data h O η r z x y T W L j n t w l j₀ i) :
    let E := 4*z^2*r+4*z
    Wave O r (eqQ2g (x-2) z E y (η*δ y)/η) (qu z T) (qu n t) (qx n t w l) ∧
    Wave O r (eqB2g (x-2) z E y/η) (bu z T W L j) (bu n t w l j₀) (bx n t w l j₀ i) := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro E
  have c := Wave.nat O r
  have wz := Wave.zero r d.rz
  have ds := dmWave g nr sm d
  have hf := (d.wh.add ds).add ((wz.add (c 4)).mul d.wm)
  have d2 : Wave O r (2:K) 2 2 0 := by simpa using c 2
  have d6 : Wave O r (6:K) 6 6 0 := by simpa using c 6
  have half := Wave.zero r (d2.base.inv (by norm_num))
  have sixth := Wave.zero r (d6.base.inv (by norm_num))
  have qq : Wave O r (eqQ2g (x-2) z E y (η*δ y)/η) (qu z T) (qu n t) (qx n t w l) := by
    convert hf.mul half using 1 <;> dsimp only [rawH,h0,h1,E] <;> push_cast <;> ring
  have u := (((c 12).mul (d.hy.add (d2.mul (d.hx.pow 2)))).add ((c 78).mul d.hx)).sub (c 122)
  have v := (d6.mul d.hx).add (c 52)
  have p := (ds.add ((((wz.sub d.hx).add d2)).mul d.wm)).sub (d2.mul qq)
  have f := (((u.mul d.wm).add (v.mul p)).add (((d6.mul wz).add (c 56)).mul qq)).sub d.wg
  refine ⟨qq,?_⟩
  convert f.mul sixth using 1 <;> dsimp only [b0,b1,rawG,E] <;> push_cast <;> ring
end
end QSR.Integration.Ord.AxisField.Lower.MixedAK
