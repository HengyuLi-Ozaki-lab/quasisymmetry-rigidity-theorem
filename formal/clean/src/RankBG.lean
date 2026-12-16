import BezoutBG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {O : ValuationSubring K} {σ : ℕ → K} {ω x : K}

structure DataLineBG (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  mem : ∀ j, σ j∈O
  nr : σ 10≠0
  sr : Reduces O (σ 10) 0
  se : Reduces O (σ 11) 0
  sz : Reduces O (σ 12) 0
  a : ∃ r, Reduces O (σ 2) r ∧ r≠0
  t : ∃ r, Reduces O (σ 14) r ∧ r≠0
  w : ∃ r, Reduces O (σ 13) r ∧ r≠0
  v : ∃ r, Reduces O (σ 9) r ∧ r≠0

structure LinesBG (O : ValuationSubring K) (σ : ℕ → K) (ω : K) : Prop where
  b : Tiny134 O ω (lineB.val.eval σ)
  c : Tiny134 O ω (lineC.val.eval σ)
  f : Tiny134 O ω (lineF.val.eval σ)
  e : Tiny134 O ω (lineE.val.eval σ)

theorem linear2BG (d : DataLineBG O σ)
    (p q : LinearBG) (b : Tiny134 O ω (p.val.eval σ))
    (c : Tiny134 O ω (q.val.eval σ)) (sr : Tiny134 O ω (σ 10^2)) :
    Tiny134 O ω ((minorBG p q).eval σ*σ 11) ∧
    Tiny134 O ω ((minorBG p q).eval σ*σ 12) := by
  have aux (l : LinearBG) (h : Tiny134 O ω (l.val.eval σ)) :
      Tiny134 O ω (l.j.eval σ*σ 11+l.k.eval σ*σ 12) := by
    simp only [LinearBG.val,add_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j] at h
    have u := h.sub (sr.mul (member131 d.mem l.q))
    rwa [add_sub_cancel_right] at u
  constructor
  · convert ((aux p b).mul (member131 d.mem q.k)).sub ((aux q c).mul (member131 d.mem p.k)) using 1
    simp only [minorBG,subHW1j_eval,mul_evalHW1j]
    ring
  · convert ((aux q c).mul (member131 d.mem p.j)).sub ((aux p b).mul (member131 d.mem q.j)) using 1
    simp only [minorBG,subHW1j_eval,mul_evalHW1j]
    ring

theorem linear3BG (d : DataLineBG O σ)
    (p q r : LinearBG) (b : Tiny134 O ω (p.val.eval σ))
    (c : Tiny134 O ω (q.val.eval σ)) (f : Tiny134 O ω (r.val.eval σ)) :
    Tiny134 O ω ((detBG p q r).eval σ * σ 10^2) := by
  convert ((f.mul (member131 d.mem (minorBG p q))).sub
    (c.mul (member131 d.mem (minorBG p r)))).add
    (b.mul (member131 d.mem (minorBG q r))) using 1
  simp only [detBG,minorBG,LinearBG.val,add_evalHW1j,subHW1j_eval,mul_evalHW1j,powHW1j_eval,atom_evalHW1j]
  ring

theorem rank2BG (d : DataLineBG O σ) (c : Tiny134 O ω ((minorBG lineB lineC).eval σ*x))
    (f : Tiny134 O ω ((minorBG lineB lineF).eval σ*x)) : Tiny134 O ω x := by
  obtain ⟨_,a,na⟩ := d.a
  obtain ⟨_,t,nt⟩ := d.t
  obtain ⟨_,v,nv⟩ := d.v
  have l := (c.mul (member131 d.mem bez21)).add (f.mul (member131 d.mem bez22))
  rw [←mul_assoc,←mul_assoc,←add_mul,bez2BG,mul_assoc] at l
  exact (Tiny134.unit138 d.co _ (by decide) l).cancel ((v.mul (a.pow 2)).mul (t.pow 6))
    (mul_ne_zero (mul_ne_zero nv (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem LinesBG.quarter (d : DataLineBG O σ) (s : LinesBG O σ (σ 10^2)) :
    Reduces O (σ 9) (1/4) := by
  letI : CharZero (ResidueField O) := d.co.characteristic
  obtain ⟨_,a,na⟩ := d.a
  obtain ⟨_,t,nt⟩ := d.t
  obtain ⟨_,w,nw⟩ := d.w
  obtain ⟨v,hv,nv⟩ := d.v
  have cf := linear3BG d lineB lineC lineF s.b s.c s.f
  have ce := linear3BG d lineB lineC lineE s.b s.c s.e
  have l := (cf.mul (member131 d.mem bez31)).add (ce.mul (member131 d.mem bez32))
  rw [←mul_assoc,←mul_assoc,←add_mul,bez3BG,mul_assoc] at l
  have p := Tiny134.unit138 d.co _ (by decide) l
  unfold Tiny134 at p
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d.nr)] at p
  have red := ((((hv.pow 3).mul (a.pow 3)).mul (t.pow 9)).mul w).mul
    (((CubicI.num O 4).mul hv).sub (Reduces.one O))
  have eq := red.unique p
  have e := (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nv) (pow_ne_zero _ na))
      (pow_ne_zero _ nt)) nw)
  have r : v=1/4 := by linear_combination e/4
  rwa [←r]

theorem LinesBG.cancel (d : DataLineBG O σ) (s : LinesBG O σ ω)
    (sr : Tiny134 O ω (σ 10^2)) : Tiny134 O ω (σ 11) ∧ Tiny134 O ω (σ 12) := by
  have c := linear2BG d lineB lineC s.b s.c sr
  have f := linear2BG d lineB lineF s.b s.f sr
  exact ⟨rank2BG d c.1 f.1,rank2BG d c.2 f.2⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
