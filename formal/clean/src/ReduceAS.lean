import LawsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K} {σ : ℕ → K}

structure Checks : Prop where
  P : check wt 9 1 3 balanceP = true
  H : check wt 9 1 3 balanceH = true
  G : check wt 9 1 3 balanceG = true
  C : check wt 9 0 2 balanceC = true

structure RawBounds (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  P : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawP).eval σ)
  H : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawH).eval σ)
  G : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawG).eval σ)

theorem Stage.pivotMP (c : Stage O R σ) :
    Reduces O (rowMP.eval σ) (-4) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,rt,_⟩ := c.t
  have t := ((((CubicI.num O 4).neg).mul (c.V.mul rt)).add ((CubicI.num O 4).neg))
  simp only [rowMP,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,
    Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  convert t using 1 <;> norm_num

theorem Stage.pivotHQ (c : Stage O R σ) :
    Reduces O (rowHQ.eval σ) 8 := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,rt,_⟩ := c.t
  have t := ((((CubicI.num O 4).neg).mul (c.V.mul rt)).add (CubicI.num O 8))
  simp only [rowHQ,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,
    Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  convert t using 1 <;> norm_num

theorem Stage.pivotGY (c : Stage O R σ) :
    Reduces O (rowGY.eval σ) 288 := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨_,rt,_⟩ := c.t
  obtain ⟨_,ra,_⟩ := c.a
  obtain ⟨_,ri,_⟩ := c.i
  have t := ((((((CubicI.num O 144).mul (ri.mul ra)).mul (c.x.mul (c.u.mul rt))).add ((((CubicI.num O 288).neg).mul ri).mul (ra.mul (c.u.mul rt)))).add ((((CubicI.num O 96).mul (ra.pow 2)).mul ((c.u.pow 2).mul (rt.pow 2))).add ((CubicI.num O 144).mul (c.V.mul rt)))).add (((((CubicI.num O 96).neg).mul (c.x.pow 2)).add ((CubicI.num O 240).mul c.x)).add ((((CubicI.num O 48).neg).mul c.y).add (((CubicI.num O 384).mul c.H).add (CubicI.num O 288)))))
  simp only [rowGY,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,
    Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  convert t using 1 <;> norm_num

structure Estimates (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  dh : Tiny134 O (R^2) (deltaM.eval σ)
  ddh : Tiny134 O (R^2) (deltaD.eval σ)
  dy : Tiny134 O (R^2) (deltaQ.eval σ)
  y : Tiny134 O (R^2) (deltaY.eval σ)
  cone : Tiny134 O (R^2) (rowcone.eval σ)

theorem reduceStage {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar}
    {m : Mark Ω B Ψ} {h : Ready u m} (c : Stage O R σ) (l : Motion h O η σ) (g : Tangent69 h O η)
    (b : RawBounds O R σ) (ch : Checks) : Estimates O R σ := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have P := c.pullP b.P ch.P
  have H := c.pullH b.H ch.H
  have G := c.pullG b.G ch.G
  have J := c.frame.sound ch.C
  rw [sumP,mul_evalHW1j] at P
  have cm := P.cancel c.pivotMP (by norm_num)
  have cd := l.dm g cm
  simp only [sumH,mul_evalHW1j,add_evalHW1j] at H
  have hh := H.sub ((cd.mul (member131 c.mem rowHD)).add
    (cm.mul (member131 c.mem rowHM)))
  rw [←add_assoc,add_sub_cancel_left] at hh
  have cq := hh.cancel c.pivotHQ (by norm_num)
  simp only [sumG,mul_evalHW1j,add_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at G
  have i : (3:K)∈O := natCast_mem O.toSubring 3
  have gg := G.sub ((((cd.mul (member131 c.mem rowGD)).mul i).add
    ((cm.mul (member131 c.mem rowGM)).mul i)).add ((cq.mul (member131 c.mem rowGQ)).mul i))
  rw [←add_assoc,add_sub_cancel_left] at gg
  have cy := gg.cancel c.pivotGY (by norm_num)
  have yy := l.dy g cy
  rw [deltaQ,subHW1j_eval,atom_evalHW1j] at cq
  have cl := ((cq.mul i).sub yy)
  rw [mul_sub,sub_sub_sub_cancel_left] at cl
  have cu := (cl.sub (cm.mul (member131 c.mem rowCM))).sub (cy.mul (member131 c.mem rowCY))
  simp only [pow_zero,one_mul,balanceC,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at J
  have pred := cu.sub J
  rw [sub_sub_cancel] at pred
  refine ⟨cm,cd,?_,cy,pred⟩
  rw [deltaQ,subHW1j_eval,atom_evalHW1j]
  exact cq

noncomputable def corrected (x E H A : K) :=
  OriginAG.cone x E H + A*(1920*H-32*(64*x^2-20*x*E+E^2))

theorem evalCone (σ : ℕ → K) (sq : σ 0^2 = -1) :
    128*rowcone.eval σ =
      corrected (σ 10) (8*σ 2*σ 0*σ 14*σ 13) (4*σ 12) (σ 9*σ 14) := by
  simp only [rowcone,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,
    Int.cast_one,Int.cast_ofNat,Int.cast_neg,corrected,OriginAG.cone]
  ring_nf
  simp only [show σ 0^3= -σ 0 by rw [pow_succ,sq];ring,sq]
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAS
