import ReadAS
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
noncomputable def goodAS : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun i => decide (i < 15))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem diff_specAS {σ : ℕ → K} {ρ : K} {D : ℕ → Form65}
    (law : ∀ i : ℕ, i < 15 → ρ*δ (σ i) = (D i).eval σ)
    (p : Form65) (ok : goodAS p = true) :
    ρ*δ (p.eval σ) = (diff131 D p).eval σ := by
  induction p with
  | lit z =>
    change ρ*δ (z:K) = ((0:ℤ):K)
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero]
  | atom i =>
    change decide (i < 15) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (goodAS x && goodAS y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ + y.eval σ) =
      (diff131 D x).eval σ + (diff131 D y).eval σ
    rw [map_add,mul_add,hx ox,hy oy]
  | mul x y hx hy =>
    change (goodAS x && goodAS y) = true at ok
    obtain ⟨ox,oy⟩ := Bool.and_eq_true_iff.mp ok
    change ρ*δ (x.eval σ * y.eval σ) =
      (diff131 D x).eval σ * y.eval σ + x.eval σ * (diff131 D y).eval σ
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,← hx ox,← hy oy]
    ring



variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K} {σ : ℕ → K}

theorem prefixMem (q : ∀ j, j<15 → σ j∈intrinsic h)
    {P : Form65} (ok : goodAS P = true) : P.eval σ∈intrinsic h := by
  induction P with
  | lit z => exact intCast_mem (intrinsic h) z
  | atom i => exact q i (of_decide_eq_true ok)
  | add x y hx hy =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact add_mem (hx u) (hy v)
  | mul x y hx hy =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact mul_mem (hx u) (hy v)

structure Motion (h : Ready u m) (O : ValuationSubring K) (η : K) (σ : ℕ → K) : Prop where
  inside : ∀ j, j<15 → σ j∈intrinsic h
  drive : ∀ j, j<15 → η*δ (σ j)=(velocity j).eval σ
  dh : η*δ (σ 16)=σ 17
  ih : σ 16∈intrinsic h

theorem Motion.dm (q : Motion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (deltaM.eval σ)) :
    Tiny134 O R (deltaD.eval σ) := by
  have ok : goodAS rowmSol=true := by decide +kernel
  rw [deltaM,subHW1j_eval,atom_evalHW1j] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem q.ih (prefixMem q.inside ok))
  rw [map_sub,mul_sub,q.dh,diff_specAS q.drive _ ok] at d
  rw [deltaD,subHW1j_eval,atom_evalHW1j]
  exact d

theorem Motion.dy (q : Motion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (deltaY.eval σ)) :
    Tiny134 O R (3*σ 15-(diff131 velocity rowySol).eval σ) := by
  have ok : goodAS rowySol=true := by decide +kernel
  rw [deltaY,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem (mul_mem (ofNat_mem (intrinsic h) 3) (q.inside 11 (by decide))) (prefixMem q.inside ok))
  have n : δ (3:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (3:ℂ)
  rw [map_sub,mul_sub,diff_specAS q.drive _ ok,Derivation.leibniz,smul_eq_mul,smul_eq_mul,n,
    mul_zero,add_zero,mul_left_comm η (3:K),q.drive 11 (by decide),velocitySlot11] at d
  exact d

structure Stage (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  frame : Frame O σ wt 9 (σ 9/R) R
  mem : ∀ j, σ j ∈ O
  a : ∃ r, Reduces O (σ 2) r ∧ r≠0
  t : ∃ r, Reduces O (σ 14) r ∧ r≠0
  i : ∃ r, Reduces O (σ 0) r ∧ r≠0
  u : Reduces O (σ 13) 0
  V : Reduces O (σ 9) 0
  x : Reduces O (σ 10) 0
  y : Reduces O (σ 11) 0
  H : Reduces O (σ 12) 0

theorem Stage.nz (c : Stage O R σ) : σ 9≠0 :=
  (div_ne_zero_iff.mp c.frame.nc).1

theorem Stage.unscale (c : Stage O R σ) {y f z : K} {b : ResidueField O}
    (p : Tiny134 O ((σ 9/R)^1*R^3) (f*y)) (fac : f=σ 9*z)
    (r : Reduces O z b) (nz : b≠0) : Tiny134 O (R^2) y := by
  have eq : (σ 9/R)^1*R^3=σ 9*R^2 := by
    rw [pow_one,pow_succ,mul_comm (R^2),←mul_assoc,div_mul_cancel₀ _ c.frame.nr]
  rw [eq,fac,mul_assoc] at p
  unfold Tiny134 at p
  rw [mul_div_mul_left _ _ c.nz] at p
  exact Tiny134.cancel p r nz


theorem Stage.pullP (c : Stage O R σ)
    (p : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawP).eval σ))
    (ch : check wt 9 1 3 balanceP = true) :
    Tiny134 O (R^2) (sumP.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound ch
  have eq : (σ 9/R)^1*R^3=σ 9*R^2 := by
    rw [pow_one,pow_succ,mul_comm (R^2),←mul_assoc,div_mul_cancel₀ _ c.frame.nr]
  rw [←eq] at p
  rw [balanceP,subHW1j_eval,mul_evalHW1j] at v
  have t := p.sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorP.eval σ=σ 9*((4:K)*(σ 0)^2*(σ 2)^2*(σ 14)^2) := by
    simp only [factorP,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  exact c.unscale t fac ((((CubicI.num O 4).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem Stage.pullH (c : Stage O R σ)
    (p : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawH).eval σ))
    (ch : check wt 9 1 3 balanceH = true) :
    Tiny134 O (R^2) (sumH.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound ch
  have eq : (σ 9/R)^1*R^3=σ 9*R^2 := by
    rw [pow_one,pow_succ,mul_comm (R^2),←mul_assoc,div_mul_cancel₀ _ c.frame.nr]
  rw [←eq] at p
  rw [balanceH,subHW1j_eval,mul_evalHW1j] at v
  have t := p.sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorH.eval σ=σ 9*((12:K)*(σ 0)^1*(σ 2)^3*(σ 14)^2) := by
    simp only [factorH,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  exact c.unscale t fac ((((CubicI.num O 12).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem Stage.pullG (c : Stage O R σ)
    (p : Tiny134 O (σ 9*R^2) ((mapForm substJet scaledRawG).eval σ))
    (ch : check wt 9 1 3 balanceG = true) :
    Tiny134 O (R^2) (sumG.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound ch
  have eq : (σ 9/R)^1*R^3=σ 9*R^2 := by
    rw [pow_one,pow_succ,mul_comm (R^2),←mul_assoc,div_mul_cancel₀ _ c.frame.nr]
  rw [←eq] at p
  rw [balanceG,subHW1j_eval,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at v
  have t := (p.mul (show (3:K)∈O from natCast_mem O.toSubring 3)).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorG.eval σ=σ 9*((8:K)*(σ 0)^2*(σ 2)^4*(σ 14)^2) := by
    simp only [factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  exact c.unscale t fac ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

end QSR.Integration.Ord.AxisField.Lower.OriginAS
