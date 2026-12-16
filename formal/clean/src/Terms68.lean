import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

noncomputable def A68 {F : Type} [CommRing F] (c w u _x y _dx _dy _ddy : F) : F :=
  c + 10*u + 5*w^2 - 13*w*y

noncomputable def R68 {F : Type} [CommRing F] (c w u x y _dx dy _ddy : F) : F :=
  -c - 4*dy + 6*u + 2*w^2 - 2*w*x - 10*w*y + 8*x*y - 8*y^2

noncomputable def DA68 {F : Type} [CommRing F] (c w u x y _dx dy _ddy : F) : F :=
  -10*c*w + 13*c*y - 13*dy*w - 20*u*w - 20*u*x + 36*u*y - 10*w^3 + 13*w^2*y

noncomputable def DDA68 {F : Type} [CommRing F] (c w u x y dx dy ddy : F) : F :=
  10*c^2 + 26*c*dy + 40*c*u + 40*c*w^2 - 26*c*w*y - 13*ddy*w - 20*dx*u + 62*dy*u + 26*dy*w^2 + 40*u^2 + 80*u*w^2 + 40*u*w*x - 72*u*w*y + 40*u*x^2 - 92*u*x*y + 36*u*y^2 + 30*w^4 - 26*w^3*y

noncomputable def DR68 {F : Type} [CommRing F] (c w u x y dx dy ddy : F) : F :=
  -4*c*w + 2*c*x + 10*c*y - 4*ddy - 2*dx*w + 8*dx*y - 10*dy*w + 8*dy*x - 16*dy*y - 8*u*w - 8*u*x + 26*u*y - 4*w^3 + 2*w^2*x + 10*w^2*y

noncomputable def G68 {F : Type} [CommRing F] (c w u x y dx dy ddy : F) : F :=
  -17*c^3 - 12*c^2*dx - 68*c^2*dy + 68*c^2*u + 59*c^2*w^2 - 102*c^2*w*x - 306*c^2*w*y + 24*c^2*x^2 + 232*c^2*x*y - 136*c^2*y^2 + 68*c*ddy*w - 48*c*ddy*x - 48*c*dx*dy + 72*c*dx*u + 46*c*dx*w^2 - 48*c*dx*w*x - 256*c*dx*w*y + 192*c*dx*x*y - 96*c*dx*y^2 - 112*c*dy*u - 2*c*dy*w^2 - 200*c*dy*w*x + 408*c*dy*w*y + 96*c*dy*x^2 - 288*c*dy*x*y - 18*c*u^2 + 792*c*u*w^2 - 324*c*u*w*x - 1666*c*u*w*y - 96*c*u*x^2 + 680*c*u*x*y - 224*c*u*y^2 + 208*c*w^4 - 278*c*w^3*x - 828*c*w^3*y + 80*c*w^2*x^2 + 832*c*w^2*x*y - 4*c*w^2*y^2 - 160*c*w*x^2*y - 400*c*w*x*y^2 + 272*c*w*y^3 + 192*c*x^2*y^2 - 192*c*x*y^3 + 448*ddy*u*w + 80*ddy*w^3 - 56*ddy*w^2*x - 48*dx*dy*w^2 + 48*dx*u^2 + 296*dx*u*w^2 - 896*dx*u*w*y + 64*dx*w^4 - 52*dx*w^3*x - 280*dx*w^3*y + 208*dx*w^2*x*y - 96*dx*w^2*y^2 - 552*dy*u^2 + 768*dy*u*w^2 - 848*dy*u*w*x + 3000*dy*u*w*y + 96*dy*w^4 - 244*dy*w^3*x + 480*dy*w^3*y + 112*dy*w^2*x^2 - 336*dy*w^2*x*y + 444*u^3 + 1682*u^2*w^2 + 692*u^2*w*x - 5924*u^2*w*y - 192*u^2*x^2 + 1392*u^2*x*y - 1488*u^2*y^2 + 1000*u*w^4 - 520*u*w^3*x - 3520*u*w^3*y - 88*u*w^2*x^2 + 2116*u*w^2*x*y + 2316*u*w^2*y^2 - 96*u*w*x^2*y - 2320*u*w*x*y^2 + 2416*u*w*y^3 + 132*w^6 - 176*w^5*x - 540*w^5*y + 56*w^4*x^2 + 624*w^4*x*y + 192*w^4*y^2 - 168*w^3*x^2*y - 488*w^3*x*y^2 + 320*w^3*y^3 + 224*w^2*x^2*y^2 - 224*w^2*x*y^3

noncomputable def w1_68 {F : Type} [CommRing F] (c w u _x _y _dx _dy _ddx _ddy : F) : F :=
  -c - 2*u - w^2

noncomputable def w2_68 {F : Type} [CommRing F] (c w u x y _dx _dy _ddx _ddy : F) : F :=
  2*c*w + 4*u*w + 4*u*x - 2*u*y + 2*w^3

noncomputable def w3_68 {F : Type} [CommRing F] (c w u x y dx dy _ddx _ddy : F) : F :=
  -2*c^2 - 8*c*u - 8*c*w^2 + 4*dx*u - 2*dy*u - 8*u^2 - 16*u*w^2 - 8*u*w*x + 4*u*w*y - 8*u*x^2 + 8*u*x*y - 2*u*y^2 - 6*w^4

noncomputable def w4_68 {F : Type} [CommRing F] (c w u x y dx dy ddx ddy : F) : F :=
  16*c^2*w + 64*c*u*w + 24*c*u*x - 12*c*u*y + 40*c*w^3 + 4*ddx*u - 2*ddy*u - 8*dx*u*w - 24*dx*u*x + 12*dx*u*y + 4*dy*u*w + 12*dy*u*x - 6*dy*u*y + 64*u^2*w + 48*u^2*x - 24*u^2*y + 80*u*w^3 + 40*u*w^2*x - 20*u*w^2*y + 16*u*w*x^2 - 16*u*w*x*y + 4*u*w*y^2 + 16*u*x^3 - 24*u*x^2*y + 12*u*x*y^2 - 2*u*y^3 + 24*w^5


end QSR.Integration.Ord.AxisField.Lower
