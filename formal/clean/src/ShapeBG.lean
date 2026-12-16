import GridYBG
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ ω : K}
variable {σ : ℕ → K}

theorem scaleGapBG {f p q r : Form65} {z : K} (a : SourceBG h O η ρ σ)
    (e : σ 10=ρ) (small : Tiny134 O ((ρ^2)^5) (z-f.eval σ))
    (test : testedBG f p q r 2=true) :
    Tiny134 O (ρ^2) (sizeBG.eval σ*(z/ρ^2)-(reducedBG p q r).eval (localBG σ ρ)) := by
  simp only [testedBG,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨p₀,p₁⟩,⟨q₀,q₁⟩⟩,⟨r₀,r₁⟩⟩,v⟩ := test
  have b := (squareFrame a.stage a.nr a.sr).sound v
  rw [pow_zero,one_mul,subHW1j_eval,mul_evalHW1j] at b
  have s := small.mul (member131 a.stage.mem sizeBG)
  rw [←pow_mul,show 2*5=6+(2+2) from rfl,pow_add,mul_sub] at s
  have u := (s.drop (O.pow_mem (as_member a.sr) 6) (pow_ne_zero _ a.nr)).add b
  rw [sub_add_sub_cancel] at u
  obtain ⟨_,rt,nt⟩ := a.stage.t
  have nx := rt.nonzero nt
  have eq : (liftedBG p q r).eval σ=ρ^2*(reducedBG p q r).eval (localBG σ ρ) := by
    rw [liftedBG,add_evalHW1j,add_evalHW1j,warpHom e a.nr nx _ p₀,
      warpHom e a.nr nx _ q₀,warpHom e a.nr nx _ r₀,p₁,q₁,r₁,
      reducedBG,add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,powHW1j_eval,atom_evalHW1j]
    rw [show localBG σ ρ 10=ρ from rfl]
    ring
  unfold Tiny134 at u ⊢
  rw [eq,pow_add,←div_div,sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ a.nr),mul_div_assoc] at u
  exact u

theorem QuadBG.Setup.big (s : QuadBG.Setup O σ ω) {p : Form65}
    (test : zeroCheck (QuadBG.cut p).a.code=true ∧ zeroCheck (QuadBG.cut p).b.code=true) :
    p.eval σ/ω∈O := by
  have v := s.sound p
  have c := as_member v.err
  rw [QuadBG.Slice.val,add_evalHW1j,add_evalHW1j,exactBB test.1 σ,
    exactBB test.2 σ,zero_add,zero_add] at c
  have l := O.add_mem _ _ c v.c
  rwa [←add_div,sub_add_cancel] at l

theorem unscale11BG {x : K} (d : Stage O (ρ^2) σ)
    (v : sizeBG.eval σ * (((139968:ℤ):K)*x)/ρ^2 ∈O) : x/ρ^2∈O := by
  letI : CharZero (ResidueField O) := d.co.characteristic
  obtain ⟨_,rt,nt⟩ := d.t
  obtain ⟨_,ra,na⟩ := d.a
  have c₁ := coef136 d.co 32768
  have c₂ := coef136 d.co 139968
  have u := (c₁.mul (ra.mul (rt.pow 3))).mul c₂
  have iu := as_member (u.inv (mul_ne_zero (mul_ne_zero (by norm_num)
    (mul_ne_zero na (pow_ne_zero _ nt))) (by norm_num)))
  have nz := u.nonzero (mul_ne_zero (mul_ne_zero (by norm_num)
    (mul_ne_zero na (pow_ne_zero _ nt))) (by norm_num))
  rw [sizeBG,mul_evalHW1j,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,
    atom_evalHW1j,atom_evalHW1j,←mul_assoc _ (((139968:ℤ):K)) x,mul_div_assoc] at v
  have l := O.mul_mem _ _ iu v
  rwa [inv_mul_cancel_left₀ nz] at l

theorem velocityBG (a : SourceBG h O η ρ σ) (e : σ 10=ρ)
    (s : QuadBG.Setup O (localBG σ ρ) (ρ^2)) :
    (σ 11/ρ^2+1+8*postBG σ ρ-32*ρ*(postBG σ ρ)^2)/ρ^2∈O := by
  have cy := a.solve.cy
  rw [gap10Y,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j] at cy
  have z := as_member (scaleGapBG a e cy checkGridY)
  have side := s.big checkJetY
  rw [diffY,subHW1j_eval,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j] at side
  have u := O.add_mem _ _ z side
  rw [←add_div,sub_add_sub_cancel] at u
  have eq : sizeBG.eval (localBG σ ρ)=sizeBG.eval σ := by
    rw [sizeBG,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,powHW1j_eval,powHW1j_eval]
    rfl
  rw [eq,←mul_sub,mul_div_assoc _ (σ 11),←mul_sub] at u
  have v := unscale11BG a.stage u
  simp only [shapeY,add_evalHW1j,mul_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one,show localBG σ ρ 9=postBG σ ρ from rfl,
    show localBG σ ρ 10=ρ from rfl] at v
  convert v using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAS
