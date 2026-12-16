import Map0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}

noncomputable def admitData (p q r : Weight) (a b c : ℤ) (m : PackT.Data) : Bool :=
  m.ok && see p q r (offset p a m.d) (offset q b m.d) (offset r c m.d) m.p

noncomputable def scalar (f : PMap) (m : PackT.Data) : PackT.Data :=
  (PackT.Data.lit m.s).mul (((f 0).mul (f 2)).power m.d)

noncomputable def result (f : PMap) (α : PackT.Data) (p q r : Weight)
    (a b c : ℤ) (m : PackT.Data) : PackT.Data :=
  (castRaw f α p q r (offset p a m.d) (offset q b m.d) (offset r c m.d) m.p).mul
    (scalar f m).inverse

theorem Image.inv [CharZero (ResidueField O)] {x : K} {w : PackT.Data}
    (a : Image O ρ x w) (z : basis ρ≠0) (nx : x≠0) (ix : x⁻¹∈O) :
    Image O ρ x⁻¹ w.inverse := by
  obtain ⟨u,ru,cu⟩ := a
  have nu : u≠0 := fun hz => (Time0s.small_iff nx).mp (hz ▸ ru) ix
  have eq := (Reduces.one O).div ru nu
  rw [one_div,one_div] at eq
  exact ⟨_,eq,cu.inverse z⟩

theorem Lens.run (g : Lens O s t u p q r σ ρ f α) {m : PackT.Data} {a b c : ℤ} {v : K}
    (val : Correct σ v m) (chk : admitData p q r a b c m=true) :
    Image O ρ (s^a*t^b*u^c*v) (result f α p q r a b c m) := by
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

theorem Image.zeroTest [CharZero (ResidueField O)] {d w : PackT.Data} {v : ResidueField O}
    (h : Image O ρ 0 d) (nz : basis ρ≠0) (eq : Correct ρ v w)
    (chk : zeroCheck (w.plus d.neg)=true) : v=0 := by
  obtain ⟨x,rx,cx⟩ := h
  have z := zero_spec (eq.plus cx.neg) nz chk
  rwa [rx.unique (Reduces.zero O),neg_zero,add_zero] at z

theorem Lens.exact (g : Lens O s t u p q r σ ρ f α) {m w : PackT.Data}
    {a b c : ℤ} {v : ResidueField O}
    (val : Correct σ 0 m) (ok : admitData p q r a b c m=true)
    (eq : Correct ρ v w) (chk : zeroCheck (w.plus (result f α p q r a b c m).neg)=true) :
    v=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have z := g.run val ok
  rw [mul_zero] at z
  exact z.zeroTest g.nzρ eq chk

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
