import Kill2jO
import Linear2j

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

theorem killRows2jO {DX DY DDY : ResidueField O} (co : ConstantsIn O)
    (g : Tangent69 h O η) (nt : t≠0) (np : p ≠ -2)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X DX) (dy : Pair74 h O η L Y DY)
    (ddy : Pair74 h O η L DY DDY)
    (db : Pair74 h O η L B (-8*X-8*(p+2)*Y-2*(p+1)*B)) (de : Pair74 h O η L E (-p*E))
    (rp : rowP2j p t w A J X Y B E DX DY DDY=0)
    (rh : rowH2j p t w A J X Y B E DX DY DDY=0)
    (rg : rowG2j p t w A J X Y B E DX DY DDY=0) : X=0 ∧ Y=0 ∧ B=0 ∧ E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold rowP2j at rp
  unfold rowH2j at rh
  unfold rowG2j at rg
  have r := (((((negPair74 ((dA.times (dp.times (dp.times de))).num 896)).add ((dt.times (dp.times de)).num 4)).add ((negPair74 ((dw.times (dp.times de)).num 160)).add ((negPair74 ((dA.times (dp.times de)).num 1536)).add ((dp.times dy).num 160)))).add (((negPair74 ((dp.times db).num 8)).add (((dt.times de).num 40).add (negPair74 ((dw.times de).num 160)))).add (((dA.times de).num 512).add ((dx.num 64).add (dy.num 192))))).add (ddy.num 32))
  simp only [Nat.cast_ofNat,Nat.cast_one] at r
  have dr := r.zero g (by linear_combination rp)
  have hy : DY=dy2j p t w A X Y B E := by
    unfold dy2j
    linear_combination rp/32
  subst DY
  unfold dy2j at rh dr rg
  have hx : DX=dx2j p t w A X Y B E := by
    unfold dx2j
    linear_combination (dr-rh)/64
  subst DX
  apply kill2j co g nt np dp dt dw dA dJ dx dy db de
  unfold obs2j
  unfold dx2j at rg
  linear_combination rg + (3*p+26)*rh/4

end QSR.Integration.Ord.AxisField.Lower
