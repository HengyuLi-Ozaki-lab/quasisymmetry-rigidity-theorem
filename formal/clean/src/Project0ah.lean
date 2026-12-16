import Fiber0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f
variable {l : ℕ} {β : PackT.Data}
variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}

noncomputable def check (l : ℕ) (p q r : Weight) (a b c : ℤ) (m : PackT.Data) : Bool :=
  m.ok && see0 l p q r (offset p a m.d) (offset q b m.d) (offset r c m.d) m.p

noncomputable def scalar (f : PMap) (m : PackT.Data) : PackT.Data :=
  (PackT.Data.lit m.s).mul (((f 0).mul (f 2)).power m.d)

noncomputable def projection (l : ℕ) (β : PackT.Data) (f : PMap) (α : PackT.Data) (p q r : Weight)
    (a b c : ℤ) (m : PackT.Data) : PackT.Data :=
  (castRaw0 l β f α p q r (offset p a m.d) (offset q b m.d) (offset r c m.d) m.p).mul
    (scalar f m).inverse

theorem Fiber.run (g : Fiber O s t u p q r σ ρ f α l β) {m : PackT.Data} {a b c : ℤ} {v : K}
    (val : Correct σ v m) (chk : check l p q r a b c m=true) :
    Image O ρ (s^a*t^b*u^c*v) (projection l β f α p q r a b c m) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (m.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (m.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((m.s:ℂ)⁻¹)
  let B := s^(p 0+p 2)*t^(q 0+q 2)*u^(r 0+r 2)*basis σ
  have nz : B≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ g.ns)
    (zpow_ne_zero _ g.nt)) (zpow_ne_zero _ g.nu)) g.nz
  have base : Image O ρ B ((f 0).mul (f 2)) := by
    convert Image.mul (show Image O ρ _ _ from g.slots 0 (by decide)) (g.slots 2 (by decide)) using 1
    unfold B basis
    rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_add₀ g.nu]
    ring
  have nat : Image O ρ (m.s:K) (.lit m.s) :=
    ⟨(m.s:ResidueField O),by simpa only [map_natCast] using g.co.specialize (m.s:ℂ),Correct.lit _ _⟩
  have invim := (nat.mul (base.pow m.d)).inv g.nzρ
    (mul_ne_zero sn (pow_ne_zero _ nz)) (by
      rw [mul_inv_rev,←inv_pow]
      exact O.toSubring.mul_mem (O.pow_mem g.unit m.d) inv)
  have stream := g.stream _ _ _ m.p all
  rw [eq] at stream
  convert stream.mul invim using 1
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ nz))).mpr
  unfold offset B
  conv_rhs =>
    rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_add₀ g.nu,zpow_mul,zpow_mul,zpow_mul,
      zpow_natCast,zpow_natCast,zpow_natCast]
  rw [mul_pow,mul_pow,mul_pow]
  ring


end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
