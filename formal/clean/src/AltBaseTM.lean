import ValueTM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

variable {t : ResidueField O}

theorem Site.eqs (s : Site h r O χ) (rows : FieldRows h r)
    (r0 : Reduces O (corrX h 0) v) (t0 : Reduces O (rawT h 0) t) :
    let φ := putConstant s.co
    let a := φ (m.a:ℂ)
    let b := φ (m.b:ℂ)
    valGate a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) t 0 0 0=0 ∧
    valBand (φ χ*(v+a*b)) a b (φ (m.lam:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ χ) v (v+a*b) (-2*(a*b)) t 0 0=0 := by
  let φ := putConstant s.co
  let a := φ (m.a:ℂ)
  let b := φ (m.b:ℂ)

  have c1 : Reduces O (rawT h 1) 0 := s.hold t0 1
  have c2 : Reduces O (rawT h 2) 0 := s.hold t0 2
  have c3 : Reduces O (rawT h 3) 0 := s.hold t0 3
  have d1 := s.wave r0 1
  have d2 := s.wave r0 2
  rw [wave_one] at d1
  rw [wave_two] at d2
  have k := s.uread (s.low rows).2 r0
  constructor

  · have f := ((((((((((((((((((((((s.co.specialize (r.K₀:ℂ)).neg).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).sub (((((num O 2).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize (m.b:ℂ))).mul (s.co.specialize χ)).mul ((s.co.specialize (m.lam:ℂ)).pow 2))).add (((((num O 10).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ))).mul (s.co.specialize ((r.p₂ 0):ℂ)))).sub ((((num O 47).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ)))).add ((((num O 112).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).mul t0)).sub ((((num O 12).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).mul c1)).sub ((((num O 4).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize χ)).mul c2)).sub (((num O 408).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize (m.lam:ℂ)))).add (((num O 784).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul t0)).add (((num O 368).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul c1)).sub (((num O 240).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul c2)).add (((num O 32).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul c3)).sub ((((((num O 4).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize (m.b:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ))).mul (s.co.specialize ((r.p₂ 2):ℂ)))).add ((((num O 8).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.f₃ 2):ℂ)))).sub ((((num O 32).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.m₂ 2):ℂ)))).sub (((((num O 12).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.p₂ 0):ℂ))).mul (s.co.specialize ((r.p₂ 2):ℂ)))).sub ((((num O 28).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.p₂ 2):ℂ)))).sub (((num O 160).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize ((r.p₂ 2):ℂ)))).add ((((num O 8).mul (s.co.specialize (m.b:ℂ))).mul (s.co.specialize χ)).mul ((s.co.specialize ((r.p₂ 2):ℂ)).pow 2)))
    simp only [Nat.cast_ofNat] at f
    have q := tiny_quotient s.clock.se s.clock.ne (by decide : 0<2) (s.gate rows)
    unfold valGate at q
    exact f.unique q

  · have f := ((((((((((((((((((((((((num O 12).mul r0).mul (s.co.specialize (m.a:ℂ))).mul ((s.co.specialize χ).pow 2)).add ((((num O 304).mul r0).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ))).add ((((num O 4).mul d1).mul (s.co.specialize (m.a:ℂ))).mul ((s.co.specialize χ).pow 2))).sub ((((num O 80).mul d1).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ))).sub ((((num O 32).mul d2).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ))).add ((((((num O 2).mul k).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize (m.b:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ)))).sub (((((num O 8).mul k).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.p₂ 0):ℂ)))).sub ((((num O 24).mul k).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ))).sub (((num O 160).mul k).mul (s.co.specialize (m.a:ℂ)))).add (((((num O 4).mul k).mul (s.co.specialize (m.b:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize ((r.p₂ 2):ℂ)))).add (((((s.co.specialize (m.a:ℂ)).pow 2).mul ((s.co.specialize (m.b:ℂ)).pow 2)).mul ((s.co.specialize χ).pow 2)).mul (s.co.specialize (m.lam:ℂ)))).add (((((num O 2).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize (m.b:ℂ))).mul ((s.co.specialize χ).pow 2)).mul (s.co.specialize ((r.p₂ 0):ℂ)))).sub ((((num O 4).mul ((s.co.specialize (m.a:ℂ)).pow 2)).mul (s.co.specialize (m.b:ℂ))).mul ((s.co.specialize χ).pow 2))).sub (((((num O 4).mul (s.co.specialize (m.a:ℂ))).mul ((s.co.specialize (m.b:ℂ)).pow 2)).mul ((s.co.specialize χ).pow 2)).mul (s.co.specialize ((r.p₂ 2):ℂ)))).add (((((num O 16).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ))).mul t0)).sub (((((num O 36).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ))).mul c1)).sub (((((num O 8).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (s.co.specialize (m.lam:ℂ))).mul c2)).sub ((((num O 16).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (t0.pow 2))).add (((((num O 72).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul t0).mul c1)).add (((((num O 16).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul t0).mul c2)).add ((((num O 16).mul (s.co.specialize (m.a:ℂ))).mul (s.co.specialize χ)).mul (c1.pow 2)))
    simp only [Nat.cast_ofNat] at f
    have q := tiny_quotient s.clock.se s.clock.ne (by decide : 0<2) (s.band rows)
    unfold valBand at q
    exact f.unique q

noncomputable def pairU (m : Mark Ω B Ψ) (r : Remaining) (χ : ℂ) : ℂ :=
  χ*((gamma m r χ:ℂ)+(m.a:ℂ)*(m.b:ℂ))

theorem Site.base (s : Site h r O χ) (rows : FieldRows h r) :
    Reduces O (rawT h 0) (putConstant s.co (beta m r χ:ℂ)) ∧
    Reduces O (corrX h 0) (putConstant s.co (gamma m r χ:ℂ)) ∧
    Reduces O (corrU h χ) (putConstant s.co (pairU m r χ)) := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  let φ := putConstant s.co
  have na := (map_ne_zero φ).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have pr := congrArg (φ.comp Complex.ofRealHom) (CommonTD.xcoef m r)
  simp only [map_zero,map_mul,map_add,map_sub,map_ofNat] at pr
  obtain ⟨v,r0⟩ := EqualAD.datum _ (s.low rows).1
  obtain ⟨t,t0⟩ := EqualAD.datum _ (s.t_mem 0).2
  have q := s.eqs rows r0 t0
  have b : t=φ (beta m r χ:ℂ) :=
    (beta_unique (s.lab.map φ) na q.1).trans (beta_map s.lab φ).symm
  have c : v=φ (gamma m r χ:ℂ) := by
    rw [gamma_map s.lab φ,←b]
    exact gamma_unique (s.lab.map φ) na pr q.2
  rw [b] at t0
  rw [c] at r0
  refine ⟨t0,r0,?_⟩
  rw [pairU,map_mul,map_add,map_mul]
  exact s.uread (s.low rows).2 r0

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
