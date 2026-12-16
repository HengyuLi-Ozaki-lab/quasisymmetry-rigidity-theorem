import Trace65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
  {ε t : F} {σ ρ : ℕ → F} {n : ℕ}

omit [CharZero F] in
theorem factor65_spec (ρ : ℕ → F) (p : Pack.Data) :
    Correct ρ (((8*p.s:ℕ):F)*(ρ 2)^p.d) (factor65 p) :=
  (Correct.lit ρ _).mul ((Correct.atom ρ 2).power p.d)

theorem Env65.result [CharZero (ResidueField O)]
    (v : Env65 O t ε σ ρ)
    (nz : basis ρ ≠ 0) (hq : ρ 0 ^ 2 = 8)
    {a w' : ResidueField O} (ha : Reduces O (ρ 2) a) (na : a ≠ 0)
    {p : Pack.Data} {w f : Form65} (hw : Reduces O (w.eval ρ) w')
    (val : Correct σ 0 p) (test : check65 n p w f = true) :
    Reduces O (f.eval ρ) 0 := by
  obtain ⟨a₁,b₁⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨a₂,b₂⟩ := Bool.and_eq_true_iff.mp a₁
  obtain ⟨ok,fit⟩ := Bool.and_eq_true_iff.mp a₂
  obtain ⟨s,_,eq⟩ := val ok
  obtain ⟨c,d,exp,hc,hd⟩ := v.track (n:=n) (p:=p.p) fit
  have ce := zero65_spec hc nz hq b₂
  have dr := zero65_spec (((Form65.code_spec ρ w).mul hd).plus
    ((factor65_spec ρ p).mul (Form65.code_spec ρ f)).neg) nz hq b₁
  rw [eq,zero_mul,zero_mul,mul_zero,ce] at exp
  have rs := hw.mul (exp.slope_zero v.nt)
  have hnat : Reduces O (((8*p.s:ℕ):F)) (((8*p.s:ℕ):ResidueField O)) :=
    ⟨(8*p.s:ℕ),by rw [← map_natCast O.subtype]; rfl,map_natCast _ _⟩
  have fact := hnat.mul (ha.pow p.d)
  have nf : (((8*p.s:ℕ):ResidueField O)) * a ^ p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by decide) s)) (pow_ne_zero _ na)
  rw [add_neg_eq_zero] at dr
  rw [dr,mul_zero] at rs
  have out := rs.div fact nf
  rw [mul_div_cancel_left₀ _ (fact.nonzero nf),zero_div] at out
  exact out

noncomputable def key65 (i : ℕ) : Bool :=
  decide (i = 2 ∨ i = 3 ∨ i = 4 ∨ (17 ≤ i ∧ i < 29) ∨ i = 34)

noncomputable def Form65.keys : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) key65 (fun _ _ a b => a && b) (fun _ _ a b => a && b)

theorem Form65.red {E : Type} [Field E] {V : ValuationSubring E}
    {ϕ : ℕ → E} {ψ : ℕ → ResidueField V} (all : ∀ i, key65 i = true → Reduces V (ϕ i) (ψ i))
    (f : Form65) (ok : f.keys = true) : Reduces V (f.eval ϕ) (f.eval ψ) := by
  induction f with
  | lit z =>
    change Reduces V (z:E) (z:ResidueField V)
    exact ⟨(z:V),map_intCast V.subtype z,map_intCast _ _⟩
  | atom i => exact all i ok
  | add f g a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact (a x).add (b y)
  | mul f g a b =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact (a x).mul (b y)

end QSR.Integration.Ord.AxisField.Fast
