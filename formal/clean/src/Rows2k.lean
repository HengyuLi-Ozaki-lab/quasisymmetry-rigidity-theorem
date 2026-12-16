import Diff02k
import Linear2k

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u m} {O : ValuationSubring K} {η L : K}
    {p t w A J X Y B E : ResidueField O}

theorem deriveRows2k {DX DY DDY : ResidueField O} (co : ConstantsIn O)
    (g : Tangent69 h O η) (nt : t≠0) (np : p ≠ -2)
    (dp : Pair74 h O η 1 p (-p*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X DX) (dy : Pair74 h O η L Y DY)
    (ddy : Pair74 h O η L DY DDY)
    (db : Pair74 h O η L B (-4*X-4*(p+2)*Y-p*B)) (de : Pair74 h O η L E (-p*E))
    (rp : rowP2k p t w A J X Y B E DX DY DDY=0)
    (rh : rowH2k p t w A J X Y B E DX DY DDY=0)
    (rg : rowG2k p t w A J X Y B E DX DY DDY=0) : DY=dy2k p t w A X Y B E ∧ DX=dx2k p t w A X Y B E ∧
    obs2k p t w A J X Y B E=0 ∧ rOne2k p t w A J X Y B E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold rowP2k at rp
  unfold rowH2k at rh
  unfold rowG2k at rg
  have r := ((((((dA.times (dp.times (dp.times (dp.times de)))).num 32).add (negPair74 ((dA.times (dp.times (dp.times de))).num 256))).add ((negPair74 ((dw.times (dp.times de)).num 80)).add ((negPair74 ((dA.times (dp.times de)).num 384)).add ((dp.times dy).num 96)))).add (((negPair74 ((dp.times db).num 8)).add ((dt.times de).num 16)).add (((dA.times de).num 512).add ((dx.num 32).add (dy.num 64))))).add (ddy.num 32))
  simp only [Nat.cast_ofNat,Nat.cast_one] at r
  have dr := r.zero g (by linear_combination rp)
  have hy : DY=dy2k p t w A X Y B E := by
    unfold dy2k
    linear_combination rp/32
  refine ⟨hy,?_⟩
  subst DY
  unfold dy2k at rh dr rg
  have hx : DX=dx2k p t w A X Y B E := by
    unfold dx2k
    linear_combination (dr-rh)/64
  refine ⟨hx,?_⟩
  subst DX
  suffices h : obs2k p t w A J X Y B E=0 from ⟨h,diff02k co g dp dt dw dA dJ dx dy db de h⟩
  unfold obs2k
  unfold dx2k at rg rh
  linear_combination rg + (3*p+26)*rh/4

end QSR.Integration.Ord.AxisField.Lower
