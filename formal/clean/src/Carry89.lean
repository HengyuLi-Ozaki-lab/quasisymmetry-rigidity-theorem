import Poly89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

theorem carry89P0 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xp : F} { d f p : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hp : Reduces J (ε^2 * xp) p)
    (zero : Reduces J (ε^4 * raw89P0 xx xd xf xp) 0) :
    2*d^2-7*d+2*f+2*p^2+5/2 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((num 4).mul (hd.pow 2)).add ((num 4).mul (hp.pow 2))).add (((num 5).mul (hx.pow 4)).add ((((num 14).neg).mul (hd.mul (hx.pow 2))).add ((num 4).mul (hf.mul hx)))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89P0 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89P1 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xp xq : F} { d f z p q : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (zero : Reduces J (ε^5 * raw89P1 xx xd xf xz xp xq) 0) :
    -16*d^2+6*d*f+41*d/2-9*f+10*p^2+6*p*q+2*z-5 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 10).neg).mul (hx.pow 5)).add (((num 32).neg).mul (hx.mul (hd.pow 2)))).add ((((num 18).neg).mul (hf.mul (hx.pow 2))).add ((num 4).mul (hx.mul hz)))).add ((((num 12).mul (hd.mul hf)).add ((num 12).mul (hp.mul hq))).add (((num 20).mul (hx.mul (hp.pow 2))).add ((num 41).mul (hd.mul (hx.pow 3))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89P1 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89P2 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xp xq xr : F} { d f z M p q r : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (zero : Reduces J (ε^6 * raw89P2 xx xd xf xz xM xp xq xr) 0) :
    2*M-16*d^3+171*d^2/2-56*d*f+20*d*p^2+8*d*z-66*d+6*f^2+34*f+26*p^2+42*p*q+8*p*r+6*q^2-11*z+25/2 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 32).neg).mul (hd.pow 3)).add (((num 12).mul (hf.pow 2)).add ((num 12).mul (hq.pow 2)))).add ((((num 25).mul (hx.pow 6)).add (((num 132).neg).mul (hd.mul (hx.pow 4)))).add ((((num 22).neg).mul (hz.mul (hx.pow 2))).add ((num 4).mul (hM.mul hx))))).add (((((num 16).mul (hd.mul hz)).add ((num 16).mul (hp.mul hr))).add (((num 40).mul (hd.mul (hp.pow 2))).add ((num 52).mul ((hp.pow 2).mul (hx.pow 2))))).add ((((num 68).mul (hf.mul (hx.pow 3))).add ((num 171).mul ((hd.pow 2).mul (hx.pow 2)))).add (((((num 112).neg).mul hd).mul (hf.mul hx)).add (((num 84).mul hp).mul (hq.mul hx))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89P2 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89P3 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xL xp xq xr xN : F} { d f z M L p q r N : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hL : Reduces J (ε^6 * xL) L)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (zero : Reduces J (ε^7 * raw89P3 xx xd xf xz xM xL xp xq xr xN) 0) :
    2*L+10*M*d-13*M+10*N*p+195*d^3-104*d^2*f-435*d^2+357*d*f+129*d*p^2+102*d*p*q-86*d*z+240*d-62*f^2+34*f*p^2+20*f*z-134*f+39*p^2+141*p*q+72*p*r+54*q^2+20*q*r+101*z/2-75/2 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((((num 75).neg).mul (hx.pow 7)).add (((num 870).neg).mul ((hd.pow 2).mul (hx.pow 3)))).add ((((num 268).neg).mul (hf.mul (hx.pow 4))).add ((((num 208).neg).mul (hf.mul (hd.pow 2))).add (((num 124).neg).mul (hx.mul (hf.pow 2)))))).add (((((num 26).neg).mul (hM.mul (hx.pow 2))).add (((num 4).mul (hL.mul hx)).add ((num 20).mul (hM.mul hd)))).add (((num 20).mul (hN.mul hp)).add (((num 40).mul (hf.mul hz)).add ((num 40).mul (hq.mul hr)))))).add (((((num 68).mul (hf.mul (hp.pow 2))).add (((num 78).mul ((hp.pow 2).mul (hx.pow 3))).add ((num 101).mul (hz.mul (hx.pow 3))))).add (((num 108).mul (hx.mul (hq.pow 2))).add (((num 390).mul (hx.mul (hd.pow 3))).add ((num 480).mul (hd.mul (hx.pow 5)))))).add ((((((num 172).neg).mul hd).mul (hx.mul hz)).add ((((num 144).mul hp).mul (hr.mul hx)).add (((num 204).mul hd).mul (hp.mul hq)))).add ((((num 258).mul hd).mul (hx.mul (hp.pow 2))).add ((((num 282).mul hp).mul (hq.mul (hx.pow 2))).add (((num 714).mul hd).mul (hf.mul (hx.pow 2))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89P3 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89P4 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xL xU xp xq xr xN xT : F} { d f z M L U p q r N T : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hL : Reduces J (ε^6 * xL) L)
    (hU : Reduces J (ε^7 * xU) U)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (hT : Reduces J (ε^6 * xT) T)
    (zero : Reduces J (ε^8 * raw89P4 xx xd xf xz xM xL xU xp xq xr xN xT) 0) :
    12*L*d-15*L-122*M*d+30*M*f+70*M+110*N*p+30*N*q+12*T*p+2*U+195*d^4-1695*d^3+1455*d^2*f+186*d^2*p^2-190*d^2*z+4575*d^2/2-270*d*f^2-2120*d*f+348*d*p^2+822*d*p*q+208*d*p*r+156*d*q^2+1275*d*z/2-1965*d/2+450*f^2+264*f*p^2+204*f*p*q-230*f*z+575*f+52*p^2*z+27*p^2+258*p*q+296*p*r+222*q^2+220*q*r+20*r^2+20*z^2-235*z+525/4 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((((num 80).mul (hr.pow 2)).add ((num 80).mul (hz.pow 2))).add (((num 525).mul (hx.pow 8)).add ((num 780).mul (hd.pow 4)))).add (((((num 6780).neg).mul ((hd.pow 3).mul (hx.pow 2))).add (((num 3930).neg).mul (hd.mul (hx.pow 6)))).add ((((num 1080).neg).mul (hd.mul (hf.pow 2))).add ((((num 940).neg).mul (hz.mul (hx.pow 4))).add (((num 760).neg).mul (hz.mul (hd.pow 2))))))).add ((((((num 60).neg).mul (hL.mul (hx.pow 2))).add ((num 8).mul (hU.mul hx))).add (((num 48).mul (hL.mul hd)).add (((num 48).mul (hT.mul hp)).add ((num 108).mul ((hp.pow 2).mul (hx.pow 4)))))).add ((((num 120).mul (hM.mul hf)).add ((num 120).mul (hN.mul hq))).add (((num 208).mul (hz.mul (hp.pow 2))).add (((num 280).mul (hM.mul (hx.pow 3))).add ((num 624).mul (hd.mul (hq.pow 2)))))))).add ((((((num 744).mul ((hd.pow 2).mul (hp.pow 2))).add ((num 888).mul ((hq.pow 2).mul (hx.pow 2)))).add (((num 1800).mul ((hf.pow 2).mul (hx.pow 2))).add ((num 2300).mul (hf.mul (hx.pow 5))))).add ((((num 9150).mul ((hd.pow 2).mul (hx.pow 4))).add ((((num 8480).neg).mul hd).mul (hf.mul (hx.pow 3)))).add (((((num 920).neg).mul hf).mul (hx.mul hz)).add (((((num 488).neg).mul hM).mul (hd.mul hx)).add (((num 440).mul hN).mul (hp.mul hx)))))).add ((((((num 816).mul hf).mul (hp.mul hq)).add (((num 832).mul hd).mul (hp.mul hr))).add ((((num 880).mul hq).mul (hr.mul hx)).add ((((num 1032).mul hp).mul (hq.mul (hx.pow 3))).add (((num 1056).mul hf).mul (hx.mul (hp.pow 2)))))).add (((((num 1184).mul hp).mul (hr.mul (hx.pow 2))).add (((num 1392).mul hd).mul ((hp.pow 2).mul (hx.pow 2)))).add ((((num 2550).mul hd).mul (hz.mul (hx.pow 2))).add ((((num 5820).mul hf).mul (hx.mul (hd.pow 2))).add (((num 3288).mul hd).mul (hp.mul (hq.mul hx)))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89P4 at zero
    convert zero using 1
    ring)
  linear_combination q/4

theorem carry89H0 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xp xq xr : F} { d f p q r : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (zero : Reduces J (ε^5 * raw89H0 xx xd xf xp xq xr) 0) :
    -15*d*p-2*d*q+2*f*p-3*p-7*q-2*r = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 7).neg).mul (hq.mul (hx.pow 2))).add ((((num 3).neg).mul (hp.mul (hx.pow 3))).add (((num 2).neg).mul (hd.mul hq)))).add ((((num 2).neg).mul (hr.mul hx)).add (((num 2).mul (hf.mul hp)).add ((((num 15).neg).mul hd).mul (hp.mul hx)))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89H0 at zero
    convert zero using 1
    ring)
  linear_combination q/1

theorem carry89H1 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xp xq xr xN : F} { d f z p q r N : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (zero : Reduces J (ε^6 * raw89H1 xx xd xf xz xp xq xr xN) 0) :
    -2*N-14*d^2*p-32*d*p-30*d*q-4*d*r-12*f*p+4*p^3+4*p*z+8*p-3*q-8*r = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 4).mul (hp.pow 3)).add (((num 14).neg).mul (hp.mul (hd.pow 2)))).add ((((num 8).neg).mul (hr.mul (hx.pow 2))).add ((((num 4).neg).mul (hd.mul hr)).add (((num 3).neg).mul (hq.mul (hx.pow 3)))))).add (((((num 2).neg).mul (hN.mul hx)).add (((num 4).mul (hp.mul hz)).add ((num 8).mul (hp.mul (hx.pow 4))))).add (((((num 32).neg).mul hd).mul (hp.mul (hx.pow 2))).add (((((num 30).neg).mul hd).mul (hq.mul hx)).add ((((num 12).neg).mul hf).mul (hp.mul hx))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89H1 at zero
    convert zero using 1
    ring)
  linear_combination q/1

theorem carry89H2 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xp xq xr xN xT : F} { d f z M p q r N T : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (hT : Reduces J (ε^6 * xT) T)
    (zero : Reduces J (ε^7 * raw89H2 xx xd xf xz xM xp xq xr xN xT) 0) :
    6*M*p-6*N*d-9*N-2*T-110*d^2*p-44*d^2*q-36*d*f*p+171*d*p/2-41*d*q-48*d*r-55*f*p-42*f*q-4*f*r+48*p^3+28*p^2*q-7*p*z-29*p/2+4*q*z+19*q/2-3*r = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((((num 88).neg).mul (hq.mul (hd.pow 2))).add (((num 29).neg).mul (hp.mul (hx.pow 5)))).add ((((num 18).neg).mul (hN.mul (hx.pow 2))).add ((((num 12).neg).mul (hN.mul hd)).add (((num 8).neg).mul (hf.mul hr))))).add (((((num 6).neg).mul (hr.mul (hx.pow 3))).add (((num 4).neg).mul (hT.mul hx))).add (((num 8).mul (hq.mul hz)).add (((num 12).mul (hM.mul hp)).add ((num 19).mul (hq.mul (hx.pow 4))))))).add (((((num 56).mul (hq.mul (hp.pow 2))).add ((num 96).mul (hx.mul (hp.pow 3)))).add (((((num 220).neg).mul hp).mul (hx.mul (hd.pow 2))).add (((((num 110).neg).mul hf).mul (hp.mul (hx.pow 2))).add ((((num 96).neg).mul hd).mul (hr.mul hx))))).add ((((((num 84).neg).mul hf).mul (hq.mul hx)).add ((((num 82).neg).mul hd).mul (hq.mul (hx.pow 2)))).add (((((num 72).neg).mul hd).mul (hf.mul hp)).add (((((num 14).neg).mul hp).mul (hx.mul hz)).add (((num 171).mul hd).mul (hp.mul (hx.pow 3))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89H2 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89H3 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xL xp xq xr xN xT xV : F} { d f z M L p q r N T V : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hL : Reduces J (ε^6 * xL) L)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (hT : Reduces J (ε^6 * xT) T)
    (hV : Reduces J (ε^7 * xV) V)
    (zero : Reduces J (ε^8 * raw89H3 xx xd xf xz xM xL xp xq xr xN xT xV) 0) :
    8*L*p+10*M*q-69*N*d-10*N*f-3*N-8*T*d-10*T-2*V-156*d^3*p+447*d^2*p-192*d^2*q-92*d^2*r-468*d*f*p-166*d*f*q+132*d*p^3-36*d*p*z-228*d*p+144*d*q-50*d*r-32*f^2*p+162*f*p-96*f*q-92*f*r+282*p^3+396*p^2*q+52*p^2*r+72*p*q^2-78*p*z+63*p/2-47*q*z-24*q+11*r = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((((num 312).neg).mul (hp.mul (hd.pow 3))).add (((num 184).neg).mul (hr.mul (hd.pow 2)))).add ((((num 64).neg).mul (hp.mul (hf.pow 2))).add (((num 48).neg).mul (hq.mul (hx.pow 5))))).add (((((num 20).neg).mul (hN.mul hf)).add (((num 20).neg).mul (hT.mul (hx.pow 2)))).add ((((num 16).neg).mul (hT.mul hd)).add (((num 6).neg).mul (hN.mul (hx.pow 3)))))).add ((((((num 4).neg).mul (hV.mul hx)).add ((num 16).mul (hL.mul hp))).add (((num 20).mul (hM.mul hq)).add ((num 22).mul (hr.mul (hx.pow 4))))).add ((((num 63).mul (hp.mul (hx.pow 6))).add ((num 104).mul (hr.mul (hp.pow 2)))).add (((num 144).mul (hp.mul (hq.pow 2))).add ((num 264).mul (hd.mul (hp.pow 3))))))).add ((((((num 564).mul ((hp.pow 3).mul (hx.pow 2))).add ((((num 456).neg).mul hd).mul (hp.mul (hx.pow 4)))).add (((((num 384).neg).mul hq).mul (hx.mul (hd.pow 2))).add ((((num 332).neg).mul hd).mul (hf.mul hq)))).add ((((((num 192).neg).mul hf).mul (hq.mul (hx.pow 2))).add ((((num 184).neg).mul hf).mul (hr.mul hx))).add (((((num 156).neg).mul hp).mul (hz.mul (hx.pow 2))).add ((((num 138).neg).mul hN).mul (hd.mul hx))))).add (((((((num 100).neg).mul hd).mul (hr.mul (hx.pow 2))).add ((((num 94).neg).mul hq).mul (hx.mul hz))).add (((((num 72).neg).mul hd).mul (hp.mul hz)).add (((num 288).mul hd).mul (hq.mul (hx.pow 3))))).add (((((num 324).mul hf).mul (hp.mul (hx.pow 3))).add (((num 792).mul hq).mul (hx.mul (hp.pow 2)))).add ((((num 894).mul hp).mul ((hd.pow 2).mul (hx.pow 2))).add ((((num 936).neg).mul hd).mul (hf.mul (hp.mul hx))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89H3 at zero
    convert zero using 1
    ring)
  linear_combination q/2

theorem carry89G0 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xp xq xr : F} { d f z p q r : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (zero : Reduces J (ε^6 * raw89G0 xx xd xf xz xp xq xr) 0) :
    -8*d^3+20*d^2/3-8*d*f+d*p^2+2*d*z+73*d/3+2*f^2-25*f/2+109*p^2/3+29*p*q+2*p*r+2*q^2+11*z/3-125/12 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 125).neg).mul (hx.pow 6)).add ((((num 96).neg).mul (hd.pow 3)).add ((num 24).mul (hf.pow 2)))).add ((((num 24).mul (hq.pow 2)).add (((num 150).neg).mul (hf.mul (hx.pow 3)))).add (((num 12).mul (hd.mul (hp.pow 2))).add ((num 24).mul (hd.mul hz))))).add ((((num 24).mul (hp.mul hr)).add (((num 44).mul (hz.mul (hx.pow 2))).add ((num 80).mul ((hd.pow 2).mul (hx.pow 2))))).add ((((num 292).mul (hd.mul (hx.pow 4))).add ((num 436).mul ((hp.pow 2).mul (hx.pow 2)))).add (((((num 96).neg).mul hd).mul (hf.mul hx)).add (((num 348).mul hp).mul (hq.mul hx))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89G0 at zero
    convert zero using 1
    ring)
  linear_combination q/12

theorem carry89G1 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xp xq xr xN : F} { d f z M p q r N : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (zero : Reduces J (ε^7 * raw89G1 xx xd xf xz xM xp xq xr xN) 0) :
    2*M*d+11*M/3+2*N*p+76*d^3/3-32*d^2*f+84*d^2-73*d*f/6+149*d*p^2+33*d*p*q-8*d*z/3-370*d/3-10*f^2-8*f*p^2+6*f*z+148*f/3+56*p^2+156*p*q+131*p*r/3+33*q^2+6*q*r-18*z+125/4 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 375).mul (hx.pow 7)).add (((num 1480).neg).mul (hd.mul (hx.pow 5)))).add ((((num 384).neg).mul (hf.mul (hd.pow 2))).add ((((num 216).neg).mul (hz.mul (hx.pow 3))).add (((num 120).neg).mul (hx.mul (hf.pow 2)))))).add (((((num 96).neg).mul (hf.mul (hp.pow 2))).add (((num 24).mul (hM.mul hd)).add ((num 24).mul (hN.mul hp)))).add (((num 44).mul (hM.mul (hx.pow 2))).add (((num 72).mul (hf.mul hz)).add ((num 72).mul (hq.mul hr)))))).add (((((num 304).mul (hx.mul (hd.pow 3))).add ((num 396).mul (hx.mul (hq.pow 2)))).add (((num 592).mul (hf.mul (hx.pow 4))).add (((num 672).mul ((hp.pow 2).mul (hx.pow 3))).add ((num 1008).mul ((hd.pow 2).mul (hx.pow 3)))))).add ((((((num 146).neg).mul hd).mul (hf.mul (hx.pow 2))).add (((((num 32).neg).mul hd).mul (hx.mul hz)).add (((num 396).mul hd).mul (hp.mul hq)))).add ((((num 524).mul hp).mul (hr.mul hx)).add ((((num 1788).mul hd).mul (hx.mul (hp.pow 2))).add (((num 1872).mul hp).mul (hq.mul (hx.pow 2))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89G1 at zero
    convert zero using 1
    ring)
  linear_combination q/12

theorem carry89G2 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xL xp xq xr xN xT : F} { d f z M L p q r N T : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hL : Reduces J (ε^6 * xL) L)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (hT : Reduces J (ε^6 * xT) T)
    (zero : Reduces J (ε^8 * raw89G2 xx xd xf xz xM xL xp xq xr xN xT) 0) :
    2*L*d+11*L/3+8*M*d/3+8*M*f-47*M/2+175*N*p/3+8*N*q+2*T*p+76*d^4/3+604*d^3/3+299*d^2*f/3+1391*d^2*p^2/6-104*d^2*z/3-2480*d^2/3-74*d*f^2+1169*d*f/3+3109*d*p^2/6+817*d*p*q+268*d*p*r/3+66*d*q^2-373*d*z/6+2355*d/4+17*f^2/6+665*f*p^2/3+10*f*p*q-86*f*z/3-740*f/3+16*p^4-25*p^2*z+23*p^2+655*p*q/2+832*p*r/3+411*q^2/2+365*q*r/3+6*r^2+6*z^2+256*z/3-875/8 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((((num 2625).neg).mul (hx.pow 8)).add ((num 144).mul (hr.pow 2))).add (((num 144).mul (hz.pow 2)).add ((num 384).mul (hp.pow 4)))).add ((((num 608).mul (hd.pow 4)).add (((num 19840).neg).mul ((hd.pow 2).mul (hx.pow 4)))).add ((((num 5920).neg).mul (hf.mul (hx.pow 5))).add ((((num 1776).neg).mul (hd.mul (hf.pow 2))).add (((num 832).neg).mul (hz.mul (hd.pow 2))))))).add ((((((num 600).neg).mul (hz.mul (hp.pow 2))).add (((num 564).neg).mul (hM.mul (hx.pow 3)))).add (((num 48).mul (hL.mul hd)).add (((num 48).mul (hT.mul hp)).add ((num 68).mul ((hf.pow 2).mul (hx.pow 2)))))).add ((((num 88).mul (hL.mul (hx.pow 2))).add ((num 192).mul (hM.mul hf))).add (((num 192).mul (hN.mul hq)).add (((num 552).mul ((hp.pow 2).mul (hx.pow 4))).add ((num 1584).mul (hd.mul (hq.pow 2)))))))).add ((((((num 2048).mul (hz.mul (hx.pow 4))).add ((num 4832).mul ((hd.pow 3).mul (hx.pow 2)))).add (((num 4932).mul ((hq.pow 2).mul (hx.pow 2))).add ((num 5564).mul ((hd.pow 2).mul (hp.pow 2))))).add ((((num 14130).mul (hd.mul (hx.pow 6))).add ((((num 1492).neg).mul hd).mul (hz.mul (hx.pow 2)))).add (((((num 688).neg).mul hf).mul (hx.mul hz)).add ((((num 64).mul hM).mul (hd.mul hx)).add (((num 240).mul hf).mul (hp.mul hq)))))).add ((((((num 1400).mul hN).mul (hp.mul hx)).add (((num 2144).mul hd).mul (hp.mul hr))).add ((((num 2392).mul hf).mul (hx.mul (hd.pow 2))).add ((((num 2920).mul hq).mul (hr.mul hx)).add (((num 5320).mul hf).mul (hx.mul (hp.pow 2)))))).add (((((num 6656).mul hp).mul (hr.mul (hx.pow 2))).add (((num 7860).mul hp).mul (hq.mul (hx.pow 3)))).add ((((num 9352).mul hd).mul (hf.mul (hx.pow 3))).add ((((num 12436).mul hd).mul ((hp.pow 2).mul (hx.pow 2))).add (((num 19608).mul hd).mul (hp.mul (hq.mul hx)))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89G2 at zero
    convert zero using 1
    ring)
  linear_combination q/24

theorem carry89G3 {F : Type} [Field F] {J : ValuationSubring F} [CharZero (ResidueField J)]
    {ε xx xd xf xz xM xL xU xp xq xr xN xT xV : F} { d f z M L U p q r N T V : ResidueField J }
    (hx : Reduces J (ε^1 * xx) 1)
    (hd : Reduces J (ε^2 * xd) d)
    (hf : Reduces J (ε^3 * xf) f)
    (hz : Reduces J (ε^4 * xz) z)
    (hM : Reduces J (ε^5 * xM) M)
    (hL : Reduces J (ε^6 * xL) L)
    (hU : Reduces J (ε^7 * xU) U)
    (hp : Reduces J (ε^2 * xp) p)
    (hq : Reduces J (ε^3 * xq) q)
    (hr : Reduces J (ε^4 * xr) r)
    (hN : Reduces J (ε^5 * xN) N)
    (hT : Reduces J (ε^6 * xT) T)
    (hV : Reduces J (ε^7 * xV) V)
    (zero : Reduces J (ε^9 * raw89G3 xx xd xf xz xM xL xU xp xq xr xN xT xV) 0) :
    8*L*d+10*L*f-29*L-32*M*d^2-410*M*d/3-34*M*f-50*M*p^2+20*M*z+397*M/3+171*N*d*p+1310*N*p/3+196*N*q+20*N*r+73*T*p+10*T*q+2*U*d+11*U/3+2*V*p+352*d^4+201*d^3*f-3810*d^3+4721*d^2*f/3+1896*d^2*p^2+1521*d^2*p*q+82*d^2*z/3+12025*d^2/2+316*d*f^2+975*d*f*p^2-246*d*f*z-23165*d*f/6+406*d*p^2+3373*d*p*q+10763*d*p*r/6+1327*d*q^2+343*d*q*r+2566*d*z/3-23485*d/8-74*f^3+384*f^2+3349*f*p^2/3+1507*f*p*q+105*f*p*r+76*f*q^2-27*f*z/2+5315*f/4+270*p^4+144*p^3*q+764*p^2*z/3-64*p*q*z+469*p*q/2+4321*p*r/6+533*q^2+5225*q*r/6+401*r^2/3-104*z^2/3-460*z+875/2 = 0 := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((((num 1776).neg).mul (hf.pow 3)).add (((num 10500).mul (hx.pow 9)).add (((num 91440).neg).mul ((hd.pow 3).mul (hx.pow 3))))).add (((((num 70455).neg).mul (hd.mul (hx.pow 7))).add (((num 11040).neg).mul (hz.mul (hx.pow 5)))).add ((((num 1200).neg).mul (hM.mul (hp.pow 2))).add (((num 832).neg).mul (hx.mul (hz.pow 2)))))).add (((((num 768).neg).mul (hM.mul (hd.pow 2))).add ((((num 696).neg).mul (hL.mul (hx.pow 3))).add ((num 48).mul (hU.mul hd)))).add ((((num 48).mul (hV.mul hp)).add ((num 88).mul (hU.mul (hx.pow 2)))).add (((num 240).mul (hL.mul hf)).add ((num 240).mul (hT.mul hq)))))).add (((((num 480).mul (hM.mul hz)).add (((num 480).mul (hN.mul hr)).add ((num 1824).mul (hf.mul (hq.pow 2))))).add ((((num 3176).mul (hM.mul (hx.pow 4))).add ((num 3208).mul (hx.mul (hr.pow 2)))).add (((num 3456).mul (hq.mul (hp.pow 3))).add ((num 4824).mul (hf.mul (hd.pow 3)))))).add ((((num 6480).mul (hx.mul (hp.pow 4))).add (((num 8448).mul (hx.mul (hd.pow 4))).add ((num 9216).mul ((hf.pow 2).mul (hx.pow 3))))).add ((((num 12792).mul ((hq.pow 2).mul (hx.pow 3))).add ((num 31890).mul (hf.mul (hx.pow 6)))).add (((num 144300).mul ((hd.pow 2).mul (hx.pow 5))).add ((((num 92660).neg).mul hd).mul (hf.mul (hx.pow 4)))))))).add ((((((((num 5904).neg).mul hd).mul (hf.mul hz)).add (((((num 3280).neg).mul hM).mul (hd.mul (hx.pow 2))).add ((((num 1536).neg).mul hp).mul (hq.mul hz)))).add ((((((num 816).neg).mul hM).mul (hf.mul hx)).add ((((num 324).neg).mul hf).mul (hz.mul (hx.pow 2)))).add ((((num 192).mul hL).mul (hd.mul hx)).add (((num 656).mul hx).mul (hz.mul (hd.pow 2)))))).add (((((num 1752).mul hT).mul (hp.mul hx)).add ((((num 2520).mul hf).mul (hp.mul hr)).add (((num 4104).mul hN).mul (hd.mul hp)))).add (((((num 4704).mul hN).mul (hq.mul hx)).add (((num 5628).mul hp).mul (hq.mul (hx.pow 4)))).add ((((num 6112).mul hx).mul (hz.mul (hp.pow 2))).add (((num 7584).mul hd).mul (hx.mul (hf.pow 2))))))).add ((((((num 8232).mul hd).mul (hq.mul hr)).add ((((num 9744).mul hd).mul ((hp.pow 2).mul (hx.pow 3))).add (((num 10480).mul hN).mul (hp.mul (hx.pow 2))))).add (((((num 17284).mul hp).mul (hr.mul (hx.pow 3))).add (((num 20528).mul hd).mul (hz.mul (hx.pow 3)))).add ((((num 20900).mul hq).mul (hr.mul (hx.pow 2))).add (((num 23400).mul hd).mul (hf.mul (hp.pow 2)))))).add ((((((num 26792).mul hf).mul ((hp.pow 2).mul (hx.pow 2))).add (((num 31848).mul hd).mul (hx.mul (hq.pow 2)))).add ((((num 36504).mul hp).mul (hq.mul (hd.pow 2))).add (((num 37768).mul hf).mul ((hd.pow 2).mul (hx.pow 2))))).add (((((num 45504).mul hx).mul ((hd.pow 2).mul (hp.pow 2))).add (((num 36168).mul hf).mul (hp.mul (hq.mul hx)))).add ((((num 43052).mul hd).mul (hp.mul (hr.mul hx))).add (((num 80952).mul hd).mul (hp.mul (hq.mul (hx.pow 2))))))))))
  simp only [Nat.cast_ofNat] at hh
  have q := hh.unique (v:=0) (by
    unfold raw89G3 at zero
    convert zero using 1
    ring)
  linear_combination q/24

end QSR.Integration.Ord.AxisField.Lower
