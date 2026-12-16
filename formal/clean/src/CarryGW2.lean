import TopGW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

noncomputable def valG0W2 {F : Type} [Field F] (t a w l u x1 x2 x3 y1 y2 y3 : F) : F :=
  (((((150*(t^4))*((u^4)*(x1^2)))+
      (-((6*(t^4))*((u^4)*x2))))+
      (((156*(t^4))*((u^3)*(x1*y1)))+
      (((48*(t^4))*((u^2)*(y1^2)))+
      (-((96*((t^3)*a))*((w*l)*((u^2)*(x1^3))))))))+
      (((-(((222*(t^3))*(a*w))*((l*(u^2))*(x1*x2))))+
      ((-((42*((t^3)*a))*((w*l)*((u^2)*x3))))+
      (-(((498*(t^3))*(a*w))*((l*u)*((x1^2)*y1))))))+
      ((-(((216*(t^3))*(a*w))*((l*u)*(x1*y2))))+
      ((-(((210*(t^3))*(a*w))*((l*u)*(x2*y1))))+
      (-((21*((t^3)*a))*((w*l)*(u*y3))))))))

theorem carryG0W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w l u x1 x2 x3 y1 y2 y3 : F}
    {t₀ a₀ w₀ l₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG0W2 t a w l u x1 x2 x3 y1 y2 y3) (valG0W2 t₀ a₀ w₀ l₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 150).mul (ht.pow 4)).mul ((hu.pow 4).mul (hx1.pow 2))).add
      ((((num 6).mul (ht.pow 4)).mul ((hu.pow 4).mul hx2)).neg)).add
      ((((num 156).mul (ht.pow 4)).mul ((hu.pow 3).mul (hx1.mul hy1))).add
      ((((num 48).mul (ht.pow 4)).mul ((hu.pow 2).mul (hy1.pow 2))).add
      ((((num 96).mul ((ht.pow 3).mul ha)).mul ((hw.mul hl).mul ((hu.pow 2).mul (hx1.pow 3)))).neg)))).add
      (((((((num 222).mul (ht.pow 3)).mul (ha.mul hw)).mul ((hl.mul (hu.pow 2)).mul (hx1.mul hx2))).neg).add
      (((((num 42).mul ((ht.pow 3).mul ha)).mul ((hw.mul hl).mul ((hu.pow 2).mul hx3))).neg).add
      (((((num 498).mul (ht.pow 3)).mul (ha.mul hw)).mul ((hl.mul hu).mul ((hx1.pow 2).mul hy1))).neg))).add
      ((((((num 216).mul (ht.pow 3)).mul (ha.mul hw)).mul ((hl.mul hu).mul (hx1.mul hy2))).neg).add
      ((((((num 210).mul (ht.pow 3)).mul (ha.mul hw)).mul ((hl.mul hu).mul (hx2.mul hy1))).neg).add
      ((((num 21).mul ((ht.pow 3).mul ha)).mul ((hw.mul hl).mul (hu.mul hy3))).neg)))))
  simp only [Nat.cast_ofNat] at d
  unfold valG0W2
  convert d using 1
  ring

noncomputable def valG1W2 {F : Type} [Field F] (t a w l j7 j8 u x1 x2 x3 y1 y2 y3 : F) : F :=
  ((((-((216*((t^3)*a))*((w*l)*(x1*(y1^2)))))+
      ((-((63*((t^3)*a))*((w*l)*(y1*y2))))+
      ((18*((t^3)*a))*((j7*(u^2))*(x1*x2)))))+
      (((6*((t^3)*a))*(j7*((u^2)*x3)))+
      (((30*((t^3)*a))*((j7*u)*((x1^2)*y1)))+
      ((24*((t^3)*a))*((j7*u)*(x1*y2))))))+
      ((((30*((t^3)*a))*((j7*u)*(x2*y1)))+
      (((3*((t^3)*a))*(j7*(u*y3)))+
      ((24*((t^3)*a))*(j7*(x1*(y1^2))))))+
      (((9*((t^3)*a))*(j7*(y1*y2)))+
      ((-((36*((t^3)*w))*((j8*(u^2))*(x1*x2))))+
      (-((12*((t^3)*w))*(j8*((u^2)*x3))))))))

theorem carryG1W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w l j7 j8 u x1 x2 x3 y1 y2 y3 : F}
    {t₀ a₀ w₀ l₀ j7₀ j8₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hj7 : Reduces O (j7) j7₀)
    (hj8 : Reduces O (j8) j8₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG1W2 t a w l j7 j8 u x1 x2 x3 y1 y2 y3) (valG1W2 t₀ a₀ w₀ l₀ j7₀ j8₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 216).mul ((ht.pow 3).mul ha)).mul ((hw.mul hl).mul (hx1.mul (hy1.pow 2)))).neg).add
      (((((num 63).mul ((ht.pow 3).mul ha)).mul ((hw.mul hl).mul (hy1.mul hy2))).neg).add
      (((num 18).mul ((ht.pow 3).mul ha)).mul ((hj7.mul (hu.pow 2)).mul (hx1.mul hx2))))).add
      ((((num 6).mul ((ht.pow 3).mul ha)).mul (hj7.mul ((hu.pow 2).mul hx3))).add
      ((((num 30).mul ((ht.pow 3).mul ha)).mul ((hj7.mul hu).mul ((hx1.pow 2).mul hy1))).add
      (((num 24).mul ((ht.pow 3).mul ha)).mul ((hj7.mul hu).mul (hx1.mul hy2)))))).add
      (((((num 30).mul ((ht.pow 3).mul ha)).mul ((hj7.mul hu).mul (hx2.mul hy1))).add
      ((((num 3).mul ((ht.pow 3).mul ha)).mul (hj7.mul (hu.mul hy3))).add
      (((num 24).mul ((ht.pow 3).mul ha)).mul (hj7.mul (hx1.mul (hy1.pow 2)))))).add
      ((((num 9).mul ((ht.pow 3).mul ha)).mul (hj7.mul (hy1.mul hy2))).add
      (((((num 36).mul ((ht.pow 3).mul hw)).mul ((hj8.mul (hu.pow 2)).mul (hx1.mul hx2))).neg).add
      ((((num 12).mul ((ht.pow 3).mul hw)).mul (hj8.mul ((hu.pow 2).mul hx3))).neg)))))
  simp only [Nat.cast_ofNat] at d
  unfold valG1W2
  convert d using 1
  ring

noncomputable def valG2W2 {F : Type} [Field F] (t a b w j8 u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  ((((-((60*((t^3)*w))*((j8*u)*((x1^2)*y1))))+
      ((-((48*((t^3)*w))*((j8*u)*(x1*y2))))+
      (-((60*((t^3)*w))*((j8*u)*(x2*y1))))))+
      ((-((6*((t^3)*w))*(j8*(u*y3))))+
      ((-((48*((t^3)*w))*(j8*(x1*(y1^2)))))+
      (-((18*((t^3)*w))*(j8*(y1*y2)))))))+
      ((((72*((t^2)*(a^3)))*(b*(u*(x1^4))))+
      ((-((216*((t^2)*(a^3)))*((b*u)*((x1^2)*x2))))+
      (-((24*((t^2)*(a^3)))*((b*u)*(x1*x3))))))+
      ((-((36*((t^2)*(a^3)))*(b*(u*(x2^2)))))+
      (((12*((t^2)*(a^3)))*(b*(u*x4)))+
      (-((72*((t^2)*(a^3)))*(b*((x1^3)*y1))))))))

theorem carryG2W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w j8 u x1 x2 x3 x4 y1 y2 y3 : F}
    {t₀ a₀ b₀ w₀ j8₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hj8 : Reduces O (j8) j8₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG2W2 t a b w j8 u x1 x2 x3 x4 y1 y2 y3) (valG2W2 t₀ a₀ b₀ w₀ j8₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 60).mul ((ht.pow 3).mul hw)).mul ((hj8.mul hu).mul ((hx1.pow 2).mul hy1))).neg).add
      (((((num 48).mul ((ht.pow 3).mul hw)).mul ((hj8.mul hu).mul (hx1.mul hy2))).neg).add
      ((((num 60).mul ((ht.pow 3).mul hw)).mul ((hj8.mul hu).mul (hx2.mul hy1))).neg))).add
      (((((num 6).mul ((ht.pow 3).mul hw)).mul (hj8.mul (hu.mul hy3))).neg).add
      (((((num 48).mul ((ht.pow 3).mul hw)).mul (hj8.mul (hx1.mul (hy1.pow 2)))).neg).add
      ((((num 18).mul ((ht.pow 3).mul hw)).mul (hj8.mul (hy1.mul hy2))).neg)))).add
      (((((num 72).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hu.mul (hx1.pow 4)))).add
      (((((num 216).mul ((ht.pow 2).mul (ha.pow 3))).mul ((hb.mul hu).mul ((hx1.pow 2).mul hx2))).neg).add
      ((((num 24).mul ((ht.pow 2).mul (ha.pow 3))).mul ((hb.mul hu).mul (hx1.mul hx3))).neg))).add
      (((((num 36).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hu.mul (hx2.pow 2)))).neg).add
      ((((num 12).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hu.mul hx4))).add
      ((((num 72).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul ((hx1.pow 3).mul hy1))).neg)))))
  simp only [Nat.cast_ofNat] at d
  unfold valG2W2
  convert d using 1
  ring

noncomputable def valG3W2 {F : Type} [Field F] (t a b w u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  ((((-((84*((t^2)*(a^3)))*(b*((x1^2)*y2))))+
      ((-((180*((t^2)*(a^3)))*((b*x1)*(x2*y1))))+
      (-((12*((t^2)*(a^3)))*(b*(x1*y3))))))+
      ((-((12*((t^2)*(a^3)))*(b*(x2*y2))))+
      (((12*((t^2)*(a^3)))*(b*(x3*y1)))+
      (-((144*((t^2)*(a^2)))*((w^2)*(u*(x1^4))))))))+
      ((((432*((t^2)*(a^2)))*(((w^2)*u)*((x1^2)*x2)))+
      (((48*((t^2)*(a^2)))*(((w^2)*u)*(x1*x3)))+
      ((72*((t^2)*(a^2)))*((w^2)*(u*(x2^2))))))+
      ((-((24*((t^2)*(a^2)))*((w^2)*(u*x4))))+
      (((144*((t^2)*(a^2)))*((w^2)*((x1^3)*y1)))+
      ((168*((t^2)*(a^2)))*((w^2)*((x1^2)*y2)))))))

theorem carryG3W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w u x1 x2 x3 x4 y1 y2 y3 : F}
    {t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG3W2 t a b w u x1 x2 x3 x4 y1 y2 y3) (valG3W2 t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 84).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul ((hx1.pow 2).mul hy2))).neg).add
      (((((num 180).mul ((ht.pow 2).mul (ha.pow 3))).mul ((hb.mul hx1).mul (hx2.mul hy1))).neg).add
      ((((num 12).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hx1.mul hy3))).neg))).add
      (((((num 12).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hx2.mul hy2))).neg).add
      ((((num 12).mul ((ht.pow 2).mul (ha.pow 3))).mul (hb.mul (hx3.mul hy1))).add
      ((((num 144).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hu.mul (hx1.pow 4)))).neg)))).add
      (((((num 432).mul ((ht.pow 2).mul (ha.pow 2))).mul (((hw.pow 2).mul hu).mul ((hx1.pow 2).mul hx2))).add
      ((((num 48).mul ((ht.pow 2).mul (ha.pow 2))).mul (((hw.pow 2).mul hu).mul (hx1.mul hx3))).add
      (((num 72).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hu.mul (hx2.pow 2)))))).add
      (((((num 24).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hu.mul hx4))).neg).add
      ((((num 144).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul ((hx1.pow 3).mul hy1))).add
      (((num 168).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul ((hx1.pow 2).mul hy2)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valG3W2
  convert d using 1
  ring

noncomputable def valG4W2 {F : Type} [Field F] (t a w u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  (((((360*((t^2)*(a^2)))*(((w^2)*x1)*(x2*y1)))+
      ((24*((t^2)*(a^2)))*((w^2)*(x1*y3))))+
      (((24*((t^2)*(a^2)))*((w^2)*(x2*y2)))+
      ((-((24*((t^2)*(a^2)))*((w^2)*(x3*y1))))+
      (-((712*(t^2))*((a^2)*((u^2)*(x1^4))))))))+
      ((((1616*((t^2)*(a^2)))*((u^2)*((x1^2)*x2)))+
      (((280*((t^2)*(a^2)))*((u^2)*(x1*x3)))+
      ((96*(t^2))*((a^2)*((u^2)*(x2^2))))))+
      ((-((48*(t^2))*((a^2)*((u^2)*x4))))+
      (((944*((t^2)*(a^2)))*(u*((x1^3)*y1)))+
      ((956*((t^2)*(a^2)))*(u*((x1^2)*y2)))))))

theorem carryG4W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w u x1 x2 x3 x4 y1 y2 y3 : F}
    {t₀ a₀ w₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG4W2 t a w u x1 x2 x3 x4 y1 y2 y3) (valG4W2 t₀ a₀ w₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 360).mul ((ht.pow 2).mul (ha.pow 2))).mul (((hw.pow 2).mul hx1).mul (hx2.mul hy1))).add
      (((num 24).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hx1.mul hy3)))).add
      ((((num 24).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hx2.mul hy2))).add
      (((((num 24).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hw.pow 2).mul (hx3.mul hy1))).neg).add
      ((((num 712).mul (ht.pow 2)).mul ((ha.pow 2).mul ((hu.pow 2).mul (hx1.pow 4)))).neg)))).add
      (((((num 1616).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hu.pow 2).mul ((hx1.pow 2).mul hx2))).add
      ((((num 280).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hu.pow 2).mul (hx1.mul hx3))).add
      (((num 96).mul (ht.pow 2)).mul ((ha.pow 2).mul ((hu.pow 2).mul (hx2.pow 2)))))).add
      (((((num 48).mul (ht.pow 2)).mul ((ha.pow 2).mul ((hu.pow 2).mul hx4))).neg).add
      ((((num 944).mul ((ht.pow 2).mul (ha.pow 2))).mul (hu.mul ((hx1.pow 3).mul hy1))).add
      (((num 956).mul ((ht.pow 2).mul (ha.pow 2))).mul (hu.mul ((hx1.pow 2).mul hy2)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valG4W2
  convert d using 1
  ring

noncomputable def valG5W2 {F : Type} [Field F] (t a w l u x1 x2 x3 y1 y2 y3 : F) : F :=
  (((((1796*((t^2)*(a^2)))*((u*x1)*(x2*y1)))+
      (((128*((t^2)*(a^2)))*(u*(x1*y3)))+
      ((24*((t^2)*(a^2)))*(u*(x2*y2)))))+
      ((-((108*((t^2)*(a^2)))*(u*(x3*y1))))+
      (((872*(t^2))*((a^2)*((x1^2)*(y1^2))))+
      ((348*((t^2)*(a^2)))*(x1*(y1*y2))))))+
      ((((12*(t^2))*((a^2)*(x2*(y1^2))))+
      (((12*(t^2))*((a^2)*(y1*y3)))+
      ((12*(t^2))*((a^2)*(y2^2)))))+
      (((1560*(t*(a^3)))*(w*(l*(x1^5))))+
      ((-((3276*(t*(a^3)))*((w*l)*((x1^3)*x2))))+
      ((732*(t*(a^3)))*((w*l)*((x1^2)*x3)))))))

theorem carryG5W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w l u x1 x2 x3 y1 y2 y3 : F}
    {t₀ a₀ w₀ l₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*valG5W2 t a w l u x1 x2 x3 y1 y2 y3) (valG5W2 t₀ a₀ w₀ l₀ u₀ x1₀ x2₀ x3₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 1796).mul ((ht.pow 2).mul (ha.pow 2))).mul ((hu.mul hx1).mul (hx2.mul hy1))).add
      ((((num 128).mul ((ht.pow 2).mul (ha.pow 2))).mul (hu.mul (hx1.mul hy3))).add
      (((num 24).mul ((ht.pow 2).mul (ha.pow 2))).mul (hu.mul (hx2.mul hy2))))).add
      (((((num 108).mul ((ht.pow 2).mul (ha.pow 2))).mul (hu.mul (hx3.mul hy1))).neg).add
      ((((num 872).mul (ht.pow 2)).mul ((ha.pow 2).mul ((hx1.pow 2).mul (hy1.pow 2)))).add
      (((num 348).mul ((ht.pow 2).mul (ha.pow 2))).mul (hx1.mul (hy1.mul hy2)))))).add
      (((((num 12).mul (ht.pow 2)).mul ((ha.pow 2).mul (hx2.mul (hy1.pow 2)))).add
      ((((num 12).mul (ht.pow 2)).mul ((ha.pow 2).mul (hy1.mul hy3))).add
      (((num 12).mul (ht.pow 2)).mul ((ha.pow 2).mul (hy2.pow 2))))).add
      ((((num 1560).mul (ht.mul (ha.pow 3))).mul (hw.mul (hl.mul (hx1.pow 5)))).add
      (((((num 3276).mul (ht.mul (ha.pow 3))).mul ((hw.mul hl).mul ((hx1.pow 3).mul hx2))).neg).add
      (((num 732).mul (ht.mul (ha.pow 3))).mul ((hw.mul hl).mul ((hx1.pow 2).mul hx3)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valG5W2
  convert d using 1
  ring

noncomputable def valG6W2 {F : Type} [Field F] (t a w l j7 j8 x1 x2 x3 x4 : F) : F :=
  (((((1320*(t*(a^3)))*((w*l)*(x1*(x2^2))))+
      ((-((84*(t*(a^3)))*((w*l)*(x1*x4))))+
      (-((252*(t*(a^3)))*((w*l)*(x2*x3))))))+
      ((-((360*t)*((a^3)*(j7*(x1^5)))))+
      (((660*(t*(a^3)))*(j7*((x1^3)*x2)))+
      (-((132*(t*(a^3)))*(j7*((x1^2)*x3)))))))+
      (((-((216*(t*(a^3)))*(j7*(x1*(x2^2)))))+
      (((12*(t*(a^3)))*(j7*(x1*x4)))+
      ((36*(t*(a^3)))*(j7*(x2*x3)))))+
      (((720*(t*(a^2)))*(w*(j8*(x1^5))))+
      ((-((1320*(t*(a^2)))*((w*j8)*((x1^3)*x2))))+
      ((264*(t*(a^2)))*((w*j8)*((x1^2)*x3)))))))

theorem carryG6W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w l j7 j8 x1 x2 x3 x4 : F}
    {t₀ a₀ w₀ l₀ j7₀ j8₀ x1₀ x2₀ x3₀ x4₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hj7 : Reduces O (j7) j7₀)
    (hj8 : Reduces O (j8) j8₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀) :
    Reduces O (ρ^6*valG6W2 t a w l j7 j8 x1 x2 x3 x4) (valG6W2 t₀ a₀ w₀ l₀ j7₀ j8₀ x1₀ x2₀ x3₀ x4₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 1320).mul (ht.mul (ha.pow 3))).mul ((hw.mul hl).mul (hx1.mul (hx2.pow 2)))).add
      (((((num 84).mul (ht.mul (ha.pow 3))).mul ((hw.mul hl).mul (hx1.mul hx4))).neg).add
      ((((num 252).mul (ht.mul (ha.pow 3))).mul ((hw.mul hl).mul (hx2.mul hx3))).neg))).add
      (((((num 360).mul ht).mul ((ha.pow 3).mul (hj7.mul (hx1.pow 5)))).neg).add
      ((((num 660).mul (ht.mul (ha.pow 3))).mul (hj7.mul ((hx1.pow 3).mul hx2))).add
      ((((num 132).mul (ht.mul (ha.pow 3))).mul (hj7.mul ((hx1.pow 2).mul hx3))).neg)))).add
      ((((((num 216).mul (ht.mul (ha.pow 3))).mul (hj7.mul (hx1.mul (hx2.pow 2)))).neg).add
      ((((num 12).mul (ht.mul (ha.pow 3))).mul (hj7.mul (hx1.mul hx4))).add
      (((num 36).mul (ht.mul (ha.pow 3))).mul (hj7.mul (hx2.mul hx3))))).add
      ((((num 720).mul (ht.mul (ha.pow 2))).mul (hw.mul (hj8.mul (hx1.pow 5)))).add
      (((((num 1320).mul (ht.mul (ha.pow 2))).mul ((hw.mul hj8).mul ((hx1.pow 3).mul hx2))).neg).add
      (((num 264).mul (ht.mul (ha.pow 2))).mul ((hw.mul hj8).mul ((hx1.pow 2).mul hx3)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valG6W2
  convert d using 1
  ring

noncomputable def valG7W2 {F : Type} [Field F] (t a w j8 x1 x2 x3 x4 : F) : F :=
  (((((432*(t*(a^2)))*((w*j8)*(x1*(x2^2))))+
      ((-((24*(t*(a^2)))*((w*j8)*(x1*x4))))+
      (-((72*(t*(a^2)))*((w*j8)*(x2*x3))))))+
      ((-(4000*((a^4)*(x1^6))))+
      (((4672*(a^4))*((x1^4)*x2))+
      (-((1200*(a^4))*((x1^3)*x3))))))+
      ((((640*(a^4))*((x1^2)*(x2^2)))+
      (((176*(a^4))*((x1^2)*x4))+
      (-((384*(a^4))*(x1*(x2*x3))))))+
      ((-(384*((a^4)*(x2^3))))+
      (((48*(a^4))*(x2*x4))+
      (48*((a^4)*(x3^2)))))))

theorem carryG7W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a w j8 x1 x2 x3 x4 : F}
    {t₀ a₀ w₀ j8₀ x1₀ x2₀ x3₀ x4₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hj8 : Reduces O (j8) j8₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀) :
    Reduces O (ρ^6*valG7W2 t a w j8 x1 x2 x3 x4) (valG7W2 t₀ a₀ w₀ j8₀ x1₀ x2₀ x3₀ x4₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 432).mul (ht.mul (ha.pow 2))).mul ((hw.mul hj8).mul (hx1.mul (hx2.pow 2)))).add
      (((((num 24).mul (ht.mul (ha.pow 2))).mul ((hw.mul hj8).mul (hx1.mul hx4))).neg).add
      ((((num 72).mul (ht.mul (ha.pow 2))).mul ((hw.mul hj8).mul (hx2.mul hx3))).neg))).add
      ((((num 4000).mul ((ha.pow 4).mul (hx1.pow 6))).neg).add
      ((((num 4672).mul (ha.pow 4)).mul ((hx1.pow 4).mul hx2)).add
      ((((num 1200).mul (ha.pow 4)).mul ((hx1.pow 3).mul hx3)).neg)))).add
      (((((num 640).mul (ha.pow 4)).mul ((hx1.pow 2).mul (hx2.pow 2))).add
      ((((num 176).mul (ha.pow 4)).mul ((hx1.pow 2).mul hx4)).add
      ((((num 384).mul (ha.pow 4)).mul (hx1.mul (hx2.mul hx3))).neg))).add
      ((((num 384).mul ((ha.pow 4).mul (hx2.pow 3))).neg).add
      ((((num 48).mul (ha.pow 4)).mul (hx2.mul hx4)).add
      ((num 48).mul ((ha.pow 4).mul (hx3.pow 2)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valG7W2
  convert d using 1
  ring

noncomputable def polyGW2 {F : Type} [Field F] (t a b w l j7 j8 u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  ((((valG0W2 t a w l u x1 x2 x3 y1 y2 y3)+
   (valG1W2 t a w l j7 j8 u x1 x2 x3 y1 y2 y3))+
   ((valG2W2 t a b w j8 u x1 x2 x3 x4 y1 y2 y3)+
   (valG3W2 t a b w u x1 x2 x3 x4 y1 y2 y3)))+
   (((valG4W2 t a w u x1 x2 x3 x4 y1 y2 y3)+
   (valG5W2 t a w l u x1 x2 x3 y1 y2 y3))+
   ((valG6W2 t a w l j7 j8 x1 x2 x3 x4)+
   (valG7W2 t a w j8 x1 x2 x3 x4))))

theorem moveGW2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w l j7 j8 u x1 x2 x3 x4 y1 y2 y3 : F}
    {t₀ a₀ b₀ w₀ l₀ j7₀ j8₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hj7 : Reduces O (j7) j7₀)
    (hj8 : Reduces O (j8) j8₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^6*polyGW2 t a b w l j7 j8 u x1 x2 x3 x4 y1 y2 y3) (polyGW2 t₀ a₀ b₀ w₀ l₀ j7₀ j8₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  unfold polyGW2
  simp only [mul_add]
  exact ((((carryG0W2 ht ha hw hl hu hx1 hx2 hx3 hy1 hy2 hy3).add
    (carryG1W2 ht ha hw hl hj7 hj8 hu hx1 hx2 hx3 hy1 hy2 hy3)).add
    ((carryG2W2 ht ha hb hw hj8 hu hx1 hx2 hx3 hx4 hy1 hy2 hy3).add
    (carryG3W2 ht ha hb hw hu hx1 hx2 hx3 hx4 hy1 hy2 hy3))).add
    (((carryG4W2 ht ha hw hu hx1 hx2 hx3 hx4 hy1 hy2 hy3).add
    (carryG5W2 ht ha hw hl hu hx1 hx2 hx3 hy1 hy2 hy3)).add
    ((carryG6W2 ht ha hw hl hj7 hj8 hx1 hx2 hx3 hx4).add
    (carryG7W2 ht ha hw hj8 hx1 hx2 hx3 hx4))))

end QSR.Integration.Ord.AxisField.Lower
