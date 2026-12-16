import Core0ag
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

noncomputable def permit (a b c : ℤ) : Bool :=
  decide (0≤a ∧ a%2=0 ∧ 0≤a+2*b ∧ 0≤c)

noncomputable def projected (f : PMap) (α : PackT.Data) (a b c : ℤ) (n : ℕ) : PackT.Data :=
  if a+2*b=0 ∧ c=0 then (α.power (a.toNat/2)).mul (mon f n 62) else .lit 0

noncomputable def see (p q r : Weight) (a b c : ℤ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z =>
    permit (a-count p i 62) (b-count q i 62) (c-count r i 62) && z)

noncomputable def castRaw (f : PMap) (α : PackT.Data) (p q r : Weight) (a b c : ℤ) :
    Raw → PackT.Data :=
  @Raw.rec (fun _ => PackT.Data) (.lit 0) (fun i d _ z =>
    ((integer d).mul (projected f α (a-count p i 62) (b-count q i 62) (c-count r i 62) i)).plus z)

theorem Lens.step (g : Lens O s t u p q r σ ρ f α) (n : ℕ) (a b c : ℤ)
    (ok : permit a b c=true) (x : K) (im : Image O ρ x (mon f n 62)) :
    Image O ρ (s^a*t^b*u^c*x) (projected f α a b c n) := by
  obtain ⟨la,ea,lb,lc⟩ := of_decide_eq_true ok
  let j := a.toNat/2
  let l := (a/2+b).toNat
  let k := c.toNat
  have aj : (j:ℤ)+(j:ℤ)=a := by unfold j;omega
  have bl : (l:ℤ)-(j:ℤ)=b := by unfold l j;omega
  have ck : (k:ℤ)=c := by unfold k;omega
  have z : s^a*t^b*u^c=(s^2/t)^j*t^l*u^k := by
    rw [←aj,←bl,←ck,zpow_add₀ g.ns,zpow_sub₀ g.nt,zpow_natCast,zpow_natCast,zpow_natCast,
      zpow_natCast,div_pow,div_eq_mul_inv,div_eq_mul_inv,pow_right_comm]
    ring
  rw [z]
  unfold projected
  split
  · next small =>
      have l0 : l=0 := by unfold l;omega
      have k0 : k=0 := by unfold k;omega
      rw [l0,k0,pow_zero,pow_zero,mul_one,mul_one]
      exact (Image.pow (show Image O ρ (s^2/t) α from g.parent) j).mul im
  · next large =>
      obtain ⟨y,ry,_⟩ := g.parent
      obtain ⟨v,rv,_⟩ := im
      have red := (((ry.pow j).mul (g.tm.pow l)).mul (g.um.pow k)).mul rv
      apply Image.zero
      by_cases hl : l=0
      · rw [zero_pow (show k≠0 by unfold l k at *;omega),mul_zero,zero_mul] at red
        exact red
      rw [zero_pow hl,mul_zero,zero_mul,zero_mul] at red
      exact red

theorem Lens.entry (g : Lens O s t u p q r σ ρ f α) (n : ℕ) (a b c d : ℤ)
    (ok : permit (a-count p n 62) (b-count q n 62) (c-count r n 62)=true) :
    Image O ρ (s^a*t^b*u^c*((d:K)*PackT.value σ n))
      ((integer d).mul (projected f α (a-count p n 62) (b-count q n 62) (c-count r n 62) n)) := by
  have m := g.step n _ _ _ ok _ (g.mono n)
  convert (Image.int g.co d).mul m using 1
  rw [zpow_sub₀ g.ns,zpow_sub₀ g.nt,zpow_sub₀ g.nu]
  have ns := zpow_ne_zero (count p n 62) g.ns
  have nt := zpow_ne_zero (count q n 62) g.nt
  have nu := zpow_ne_zero (count r n 62) g.nu
  field_simp
  ring

theorem Lens.stream (g : Lens O s t u p q r σ ρ f α) (a b c : ℤ) (m : Raw)
    (ok : see p q r a b c m=true) :
    Image O ρ (s^a*t^b*u^c*m.meaning σ) (castRaw f α p q r a b c m) := by
  induction m with
  | nil =>
    change Image O ρ (_*(0:K)) (.lit 0)
    rw [mul_zero]
    exact Image.zero (Reduces.zero _)
  | node n d m ih =>
    change (permit (a-count p n 62) (b-count q n 62) (c-count r n 62) && see p q r a b c m)=true at ok
    obtain ⟨l,z⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add]
    exact (g.entry n a b c d l).add (ih z)

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
