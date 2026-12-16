import TopHW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

noncomputable def valH0W2 {F : Type} [Field F] (t a b w u x1 x2 y1 y2 : F) : F :=
  (((((20*((t^3)*a))*(b*((u^2)*(x1^2))))+
      ((20*((t^3)*a))*(b*((u^2)*x2))))+
      (((60*((t^3)*a))*((b*u)*(x1*y1)))+
      ((10*((t^3)*a))*(b*(u*y2)))))+
      ((((10*(t^3))*(a*(b*(y1^2))))+
      ((20*(t^3))*((w^2)*((u^2)*(x1^2)))))+
      (((20*(t^3))*((w^2)*((u^2)*x2)))+
      ((60*((t^3)*(w^2)))*(u*(x1*y1))))))

theorem carryH0W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w u x1 x2 y1 y2 : F}
    {t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ y1₀ y2₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀) :
    Reduces O (ρ^5*valH0W2 t a b w u x1 x2 y1 y2) (valH0W2 t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ y1₀ y2₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 20).mul ((ht.pow 3).mul ha)).mul (hb.mul ((hu.pow 2).mul (hx1.pow 2)))).add
      (((num 20).mul ((ht.pow 3).mul ha)).mul (hb.mul ((hu.pow 2).mul hx2)))).add
      ((((num 60).mul ((ht.pow 3).mul ha)).mul ((hb.mul hu).mul (hx1.mul hy1))).add
      (((num 10).mul ((ht.pow 3).mul ha)).mul (hb.mul (hu.mul hy2))))).add
      (((((num 10).mul (ht.pow 3)).mul (ha.mul (hb.mul (hy1.pow 2)))).add
      (((num 20).mul (ht.pow 3)).mul ((hw.pow 2).mul ((hu.pow 2).mul (hx1.pow 2))))).add
      ((((num 20).mul (ht.pow 3)).mul ((hw.pow 2).mul ((hu.pow 2).mul hx2))).add
      (((num 60).mul ((ht.pow 3).mul (hw.pow 2))).mul (hu.mul (hx1.mul hy1))))))
  simp only [Nat.cast_ofNat] at d
  unfold valH0W2
  convert d using 1
  ring

noncomputable def valH1W2 {F : Type} [Field F] (t a b w u x1 x2 y1 y2 : F) : F :=
  (((((10*(t^3))*((w^2)*(u*y2)))+
      ((10*(t^3))*((w^2)*(y1^2))))+
      (((24*(t^3))*((u^3)*(x1^2)))+
      ((24*(t^3))*((u^3)*x2))))+
      ((((72*(t^3))*((u^2)*(x1*y1)))+
      ((12*(t^3))*((u^2)*y2)))+
      (((12*(t^3))*(u*(y1^2)))+
      (((200*t)*((a^3)*(b*(x1^4))))+
      (-((280*(t*(a^3)))*(b*((x1^2)*x2))))))))

theorem carryH1W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w u x1 x2 y1 y2 : F}
    {t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ y1₀ y2₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀) :
    Reduces O (ρ^5*valH1W2 t a b w u x1 x2 y1 y2) (valH1W2 t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ y1₀ y2₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 10).mul (ht.pow 3)).mul ((hw.pow 2).mul (hu.mul hy2))).add
      (((num 10).mul (ht.pow 3)).mul ((hw.pow 2).mul (hy1.pow 2)))).add
      ((((num 24).mul (ht.pow 3)).mul ((hu.pow 3).mul (hx1.pow 2))).add
      (((num 24).mul (ht.pow 3)).mul ((hu.pow 3).mul hx2)))).add
      (((((num 72).mul (ht.pow 3)).mul ((hu.pow 2).mul (hx1.mul hy1))).add
      (((num 12).mul (ht.pow 3)).mul ((hu.pow 2).mul hy2))).add
      ((((num 12).mul (ht.pow 3)).mul (hu.mul (hy1.pow 2))).add
      ((((num 200).mul ht).mul ((ha.pow 3).mul (hb.mul (hx1.pow 4)))).add
      ((((num 280).mul (ht.mul (ha.pow 3))).mul (hb.mul ((hx1.pow 2).mul hx2))).neg)))))
  simp only [Nat.cast_ofNat] at d
  unfold valH1W2
  convert d using 1
  ring

noncomputable def valH2W2 {F : Type} [Field F] (t a b w u x1 x2 x3 : F) : F :=
  (((((40*(t*(a^3)))*(b*(x1*x3)))+
      ((40*t)*((a^3)*(b*(x2^2)))))+
      (((200*t)*((a^2)*((w^2)*(x1^4))))+
      (-((280*(t*(a^2)))*((w^2)*((x1^2)*x2))))))+
      ((((40*(t*(a^2)))*((w^2)*(x1*x3)))+
      ((40*t)*((a^2)*((w^2)*(x2^2)))))+
      (((312*t)*((a^2)*(u*(x1^4))))+
      (-((552*(t*(a^2)))*(u*((x1^2)*x2)))))))

theorem carryH2W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w u x1 x2 x3 : F}
    {t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ x3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀) :
    Reduces O (ρ^5*valH2W2 t a b w u x1 x2 x3) (valH2W2 t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ x3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 40).mul (ht.mul (ha.pow 3))).mul (hb.mul (hx1.mul hx3))).add
      (((num 40).mul ht).mul ((ha.pow 3).mul (hb.mul (hx2.pow 2))))).add
      ((((num 200).mul ht).mul ((ha.pow 2).mul ((hw.pow 2).mul (hx1.pow 4)))).add
      ((((num 280).mul (ht.mul (ha.pow 2))).mul ((hw.pow 2).mul ((hx1.pow 2).mul hx2))).neg))).add
      (((((num 40).mul (ht.mul (ha.pow 2))).mul ((hw.pow 2).mul (hx1.mul hx3))).add
      (((num 40).mul ht).mul ((ha.pow 2).mul ((hw.pow 2).mul (hx2.pow 2))))).add
      ((((num 312).mul ht).mul ((ha.pow 2).mul (hu.mul (hx1.pow 4)))).add
      ((((num 552).mul (ht.mul (ha.pow 2))).mul (hu.mul ((hx1.pow 2).mul hx2))).neg))))
  simp only [Nat.cast_ofNat] at d
  unfold valH2W2
  convert d using 1
  ring

noncomputable def valH3W2 {F : Type} [Field F] (t a u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  (((((24*(t*(a^2)))*(u*(x1*x3)))+
      ((12*t)*((a^2)*(u*(x2^2)))))+
      (((12*t)*((a^2)*(u*x4)))+
      (-((72*t)*((a^2)*((x1^3)*y1))))))+
      (((-((84*t)*((a^2)*((x1^2)*y2))))+
      (-((180*(t*(a^2)))*(x1*(x2*y1)))))+
      ((-((12*t)*((a^2)*(x1*y3))))+
      ((-((12*t)*((a^2)*(x2*y2))))+
      ((12*t)*((a^2)*(x3*y1)))))))

theorem carryH3W2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a u x1 x2 x3 x4 y1 y2 y3 : F}
    {t₀ a₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀ : ResidueField O}
    (ht : Reduces O (ρ*t) t₀)
    (ha : Reduces O (a) a₀)
    (hu : Reduces O (u) u₀)
    (hx1 : Reduces O (ρ*x1) x1₀)
    (hx2 : Reduces O (ρ^2*x2) x2₀)
    (hx3 : Reduces O (ρ^3*x3) x3₀)
    (hx4 : Reduces O (ρ^4*x4) x4₀)
    (hy1 : Reduces O (ρ*y1) y1₀)
    (hy2 : Reduces O (ρ^2*y2) y2₀)
    (hy3 : Reduces O (ρ^3*y3) y3₀) :
    Reduces O (ρ^5*valH3W2 t a u x1 x2 x3 x4 y1 y2 y3) (valH3W2 t₀ a₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 24).mul (ht.mul (ha.pow 2))).mul (hu.mul (hx1.mul hx3))).add
      (((num 12).mul ht).mul ((ha.pow 2).mul (hu.mul (hx2.pow 2))))).add
      ((((num 12).mul ht).mul ((ha.pow 2).mul (hu.mul hx4))).add
      ((((num 72).mul ht).mul ((ha.pow 2).mul ((hx1.pow 3).mul hy1))).neg))).add
      ((((((num 84).mul ht).mul ((ha.pow 2).mul ((hx1.pow 2).mul hy2))).neg).add
      ((((num 180).mul (ht.mul (ha.pow 2))).mul (hx1.mul (hx2.mul hy1))).neg)).add
      (((((num 12).mul ht).mul ((ha.pow 2).mul (hx1.mul hy3))).neg).add
      (((((num 12).mul ht).mul ((ha.pow 2).mul (hx2.mul hy2))).neg).add
      (((num 12).mul ht).mul ((ha.pow 2).mul (hx3.mul hy1)))))))
  simp only [Nat.cast_ofNat] at d
  unfold valH3W2
  convert d using 1
  ring

noncomputable def polyHW2 {F : Type} [Field F] (t a b w u x1 x2 x3 x4 y1 y2 y3 : F) : F :=
  (((valH0W2 t a b w u x1 x2 y1 y2)+
   (valH1W2 t a b w u x1 x2 y1 y2))+
   ((valH2W2 t a b w u x1 x2 x3)+
   (valH3W2 t a u x1 x2 x3 x4 y1 y2 y3)))

theorem moveHW2 {F : Type} [Field F] {O : ValuationSubring F} {ρ t a b w u x1 x2 x3 x4 y1 y2 y3 : F}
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
    Reduces O (ρ^5*polyHW2 t a b w u x1 x2 x3 x4 y1 y2 y3) (polyHW2 t₀ a₀ b₀ w₀ u₀ x1₀ x2₀ x3₀ x4₀ y1₀ y2₀ y3₀) := by
  unfold polyHW2
  simp only [mul_add]
  exact (((carryH0W2 ht ha hb hw hu hx1 hx2 hy1 hy2).add
    (carryH1W2 ht ha hb hw hu hx1 hx2 hy1 hy2)).add
    ((carryH2W2 ht ha hb hw hu hx1 hx2 hx3).add
    (carryH3W2 ht ha hu hx1 hx2 hx3 hx4 hy1 hy2 hy3)))

end QSR.Integration.Ord.AxisField.Lower
