import Identity126
import Input126
import Last126
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


theorem project126 {O : ValuationSubring K} {ρ G x y z : K} {t μ : ResidueField O}
    (co : ConstantsIn O) (ng : G ≠ 0) (nu : μ ≠ 0) (yz : y*z=1)
    (cub : cubic126 t μ=0) (qp : pol124 t μ=0)
    (st : Reduces O x t) (tiny : Reduces O y μ) (sz : Reduces O z (1/μ))
    (dx : Reduces O (ρ*δ x/G) ((1/μ+t+2*t^2)/2))
    (dz : Reduces O (ρ*δ z/G) (-(1/μ)))
    (sg : Reduces O ((ρ*δ G/G-1)/G) (1+t))
    (sx : Reduces O ((ρ*δ x/G-(z+x+2*x^2)/2)/G) (t/μ))
    (sy : Reduces O ((ρ*δ y/G-y)/G) ((3+μ*t*(1+2*t))/2))
    (c : Reduces O (cubic126 x y/G) (-(adjust126 t (1/μ))))
    (r : Reduces O (ρ*δ (test126 G x y z)/G^2) (expected126 t μ)) :
    Reduces O (pol124 x y/G) (lift124 t μ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have id := identity126 (ρ:=ρ) (x:=x) ng yz
  have eq := last126 t μ nu cub qp
  dsimp only at id eq
  rw [id,← eq]
  have one := Reduces.one O
  have a2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have a4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have a6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have a13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have a19 : Reduces O 19 19 := by simpa only [map_ofNat] using co.specialize (19:ℂ)
  have a30 : Reduces O 30 30 := by simpa only [map_ofNat] using co.specialize (30:ℂ)
  have a32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have a60 : Reduces O 60 60 := by simpa only [map_ofNat] using co.specialize (60:ℂ)
  have sb := ((a19.mul st).add (a30.mul (st.pow 2))).sub (a13.mul sz)
  have ax := (a32.add (tiny.mul (one.add (a4.mul st)))).mul sx
  have ay := (st.mul (one.add (a2.mul st))).mul sy
  have bx := (a19.add (a60.mul st)).mul dx
  have l := (((ax.add ay).add (sg.mul sb)).add bx).sub (a13.mul dz)
  exact ((a2.mul tiny).mul (r.sub l)).add ((((a6.mul st).add a4).mul tiny).mul c)

end QSR.Integration.Ord.AxisField.Lower

