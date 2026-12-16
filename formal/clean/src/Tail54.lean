import Bound54
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

noncomputable def rawTail {F : Type} [Field F] (c : ℕ → F) (x y z p v w s : F) : F :=
    (((((c 0 +
    (c 1*s +
    c 2*w)) +
    (c 3*w*w +
    (c 4*v +
    c 5*v*s))) +
    ((c 6*v*w +
    (c 7*v*v +
    c 8*v*v*w)) +
    (c 9*v*v*v +
    (c 10*p +
    c 11*p*v)))) +
    (((c 12*z +
    (c 13*z*w +
    c 14*z*v)) +
    (c 15*y +
    (c 16*y*w +
    c 17*y*v))) +
    ((c 18*y*v*v +
    (c 19*y*z +
    c 20*y*y)) +
    ((c 21*y*y*v +
    c 22*x) +
    (c 23*x*s +
    c 24*x*w))))) +
    ((((c 25*x*v +
    (c 26*x*v*w +
    c 27*x*v*v)) +
    (c 28*x*v*v*v +
    (c 29*x*p +
    c 30*x*z))) +
    ((c 31*x*z*v +
    (c 32*x*y +
    c 33*x*y*w)) +
    ((c 34*x*y*v +
    c 35*x*y*y) +
    (c 36*x*x +
    c 37*x*x*s)))) +
    (((c 38*x*x*w +
    (c 39*x*x*v +
    c 40*x*x*v*v)) +
    (c 41*x*x*z +
    (c 42*x*x*y +
    c 43*x*x*y*v))) +
    ((c 44*x*x*x +
    (c 45*x*x*x*w +
    c 46*x*x*x*v)) +
    ((c 47*x*x*x*y +
    c 48*x*x*x*x) +
    (c 49*x*x*x*x*v +
    c 50*x*x*x*x*x))))))

theorem tail_scaled {F : Type} [Field F] {O : ValuationSubring F}
    {c : ℕ → F} {t e x y z p v w s : F} (ht : t ∈ O) (he : e ∈ O)
    (hc : ∀ n, c n ∈ O)
    (hx : Fits O t e 1 0 x)
    (hy : Fits O t e 2 1 y)
    (hz : Fits O t e 3 2 z)
    (hp : Fits O t e 4 3 p)
    (hv : Fits O t e 1 0 v)
    (hw : Fits O t e 2 1 w)
    (hs : Fits O t e 3 2 s) :
    Fits O t e 5 4 (rawTail c x y z p v w s) := by
  exact (((((((Fits.of_mem (t:=t) (e:=e) (hc 0)).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 1)).mul hs).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((Fits.of_mem (t:=t) (e:=e) (hc 2)).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 3)).mul hw).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 4)).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 5)).mul hv).mul hs).up ht he (c:=5) (d:=4) (by decide) (by decide))))).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 6)).mul hv).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 7)).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 8)).mul hv).mul hv).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 9)).mul hv).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 10)).mul hp).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 11)).mul hp).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)))))).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 12)).mul hz).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 13)).mul hz).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 14)).mul hz).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 15)).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 16)).mul hy).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 17)).mul hy).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide))))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 18)).mul hy).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 19)).mul hy).mul hz).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 20)).mul hy).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 21)).mul hy).mul hy).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((Fits.of_mem (t:=t) (e:=e) (hc 22)).mul hx).up ht he (c:=5) (d:=4) (by decide) (by decide))).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 23)).mul hx).mul hs).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 24)).mul hx).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide))))))).add
    ((((((((Fits.of_mem (t:=t) (e:=e) (hc 25)).mul hx).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 26)).mul hx).mul hv).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 27)).mul hx).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 28)).mul hx).mul hv).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 29)).mul hx).mul hp).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((Fits.of_mem (t:=t) (e:=e) (hc 30)).mul hx).mul hz).up ht he (c:=5) (d:=4) (by decide) (by decide))))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 31)).mul hx).mul hz).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 32)).mul hx).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 33)).mul hx).mul hy).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 34)).mul hx).mul hy).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 35)).mul hx).mul hy).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide))).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 36)).mul hx).mul hx).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((Fits.of_mem (t:=t) (e:=e) (hc 37)).mul hx).mul hx).mul hs).up ht he (c:=5) (d:=4) (by decide) (by decide)))))).add
    ((((((((Fits.of_mem (t:=t) (e:=e) (hc 38)).mul hx).mul hx).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 39)).mul hx).mul hx).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 40)).mul hx).mul hx).mul hv).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 41)).mul hx).mul hx).mul hz).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 42)).mul hx).mul hx).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 43)).mul hx).mul hx).mul hy).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide))))).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 44)).mul hx).mul hx).mul hx).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 45)).mul hx).mul hx).mul hx).mul hw).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 46)).mul hx).mul hx).mul hx).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)))).add
    ((((((((Fits.of_mem (t:=t) (e:=e) (hc 47)).mul hx).mul hx).mul hx).mul hy).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    ((((((Fits.of_mem (t:=t) (e:=e) (hc 48)).mul hx).mul hx).mul hx).mul hx).up ht he (c:=5) (d:=4) (by decide) (by decide))).add
    ((((((((Fits.of_mem (t:=t) (e:=e) (hc 49)).mul hx).mul hx).mul hx).mul hx).mul hv).up ht he (c:=5) (d:=4) (by decide) (by decide)).add
    (((((((Fits.of_mem (t:=t) (e:=e) (hc 50)).mul hx).mul hx).mul hx).mul hx).mul hx).up ht he (c:=5) (d:=4) (by decide) (by decide))))))))

end QSR.Integration.Ord.AxisField.Lower
