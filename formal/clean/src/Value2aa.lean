import Witness2z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem move {A T W L F S Z D G : K} {a t w p f s z d g : ResidueField O}
    (ha : Reduces O A a) (ht : Reduces O T t) (hw : Reduces O W w)
    (hp : Reduces O L p) (hf : Reduces O F f) (hs : Reduces O S s)
    (hz : Reduces O Z z) (hd : Reduces O D d) (hg : Reduces O G g) :
    Reduces O (coefficientP2j A 0 0 W T 0 0 0 0 L F 0 S Z D G 0)
      (coefficientP2j a 0 0 w t 0 0 0 0 p f 0 s z d g 0) := by
  obtain ⟨A₁,vA,wA⟩ := ha
  change O.subtype A₁ = _ at vA
  obtain ⟨T₁,vT,wT⟩ := ht
  change O.subtype T₁ = _ at vT
  obtain ⟨W₁,vW,wW⟩ := hw
  change O.subtype W₁ = _ at vW
  obtain ⟨L₁,vL,wL⟩ := hp
  change O.subtype L₁ = _ at vL
  obtain ⟨F₁,vF,wF⟩ := hf
  change O.subtype F₁ = _ at vF
  obtain ⟨S₁,vS,wS⟩ := hs
  change O.subtype S₁ = _ at vS
  obtain ⟨Z₁,vZ,wZ⟩ := hz
  change O.subtype Z₁ = _ at vZ
  obtain ⟨D₁,vD,wD⟩ := hd
  change O.subtype D₁ = _ at vD
  obtain ⟨G₁,vG,wG⟩ := hg
  change O.subtype G₁ = _ at vG
  refine ⟨coefficientP2j A₁ 0 0 W₁ T₁ 0 0 0 0 L₁ F₁ 0 S₁ Z₁ D₁ G₁ 0,?_,?_⟩
  · change O.subtype (coefficientP2j A₁ 0 0 W₁ T₁ 0 0 0 0 L₁ F₁ 0 S₁ Z₁ D₁ G₁ 0) = _
    simp only [coefficientP2j,map_add,map_mul,map_neg,map_pow,map_ofNat,vA,vT,vW,vL,vF,vS,vZ,vD,vG]
  · simp only [coefficientP2j,map_add,map_mul,map_neg,map_pow,map_ofNat,wA,wT,wW,wL,wF,wS,wZ,wD,wG]

theorem compute {F : Type} [_root_.Field F] [CharZero F] (a s t w z : F)
    (sq : s^2 = -4*a^2) (zt : s*t = 8*z) (nt : t≠0) (nz : z≠0) :
    -(coefficientP2j a 0 0 w t 0 0 0 0 (-2) 8 0 s z (4*z) (8*z) 0)/(4*t*z^2) =
       2048*(-s/4)/t^3-16 := by
  have cc : coefficientP2j a 0 0 w t 0 0 0 0 (-2) 8 0 s z (4*z) (8*z) 0 =
      32*s^3+64*t*z^2 := by
    unfold coefficientP2j
    linear_combination (3*w*t^2-32*s)*sq - 3*w*s*t*zt
  rw [cc]
  have zval : z=s*t/8 := by linear_combination -zt/8
  rw [zval]
  have ns : s≠0 := by
    intro e
    apply nz
    rw [zval,e,zero_mul,zero_div]
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.Force2aa
