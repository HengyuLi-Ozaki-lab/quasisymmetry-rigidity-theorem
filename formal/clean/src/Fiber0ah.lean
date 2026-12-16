import Static0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f
structure Fiber (O : ValuationSubring K) (s t u : K) (p q r : Weight) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) (f : PMap) (α : PackT.Data) (l : ℕ) (β : PackT.Data) : Prop extends
    Lens O s t u p q r σ ρ f α where
  depth : Image O ρ (t^l/u) β

variable {l : ℕ} {β : PackT.Data}
variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}

noncomputable def permit0 (l : ℕ) (a b c : ℤ) : Bool :=
  decide (0≤a ∧ a%2=0 ∧ 0≤a+2*b ∧ 0≤a+2*b+2*l*c)

noncomputable def projected0 (f : PMap) (α : PackT.Data) (l : ℕ) (β : PackT.Data) (a b c : ℤ) (n : ℕ) : PackT.Data :=
  if a+2*b+2*l*c=0 ∧ c≤0 then
    ((α.power (a.toNat/2)).mul (β.power (-c).toNat)).mul (mon f n 62) else .lit 0

noncomputable def see0 (l : ℕ) (p q r : Weight) (a b c : ℤ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z =>
    permit0 l (a-count p i 62) (b-count q i 62) (c-count r i 62) && z)

noncomputable def castRaw0 (l : ℕ) (β : PackT.Data) (f : PMap) (α : PackT.Data) (p q r : Weight) (a b c : ℤ) :
    Raw → PackT.Data :=
  @Raw.rec (fun _ => PackT.Data) (.lit 0) (fun i d _ z =>
    ((integer d).mul (projected0 f α l β (a-count p i 62) (b-count q i 62) (c-count r i 62) i)).plus z)

theorem Fiber.step (g : Fiber O s t u p q r σ ρ f α l β) (n : ℕ) (a b c : ℤ)
    (ok : permit0 l a b c=true) (x : K) (im : Image O ρ x (mon f n 62)) :
    Image O ρ (s^a*t^b*u^c*x) (projected0 f α l β a b c n) := by
  obtain ⟨la,ea,lb,lc⟩ := of_decide_eq_true ok

  let j := a.toNat/2
  let m := (a/2+b).toNat
  have aj : (j:ℤ)+(j:ℤ)=a := by unfold j;omega
  have bl : (m:ℤ)-(j:ℤ)=b := by unfold m j;omega
  have z : s^a*t^b=(s^2/t)^j*t^m := by
    rw [←aj,←bl,zpow_add₀ g.ns,zpow_sub₀ g.nt,zpow_natCast,zpow_natCast,zpow_natCast,
      div_pow,div_eq_mul_inv,div_eq_mul_inv,pow_right_comm]
    ring
  rw [z,mul_assoc _ _ (u^c)]
  have img := Image.pow (show Image O ρ (s^2/t) α from g.parent) j
  by_cases hc : c≤0
  · let d := (-c).toNat
    have dc : (d:ℤ)= -c := by unfold d;omega
    have rn : 0≤(m:ℤ)-(l:ℤ)*d := by
      rw [dc,mul_neg]
      linarith
    let k := ((m:ℤ)-(l:ℤ)*d).toNat
    have ek : (k:ℤ)=(m:ℤ)-(l:ℤ)*d := Int.toNat_of_nonneg rn
    have eq : t^m*u^c=(t^l/u)^d*t^k := by
      rw [div_pow,←pow_mul,div_eq_mul_inv,←zpow_natCast u,dc,zpow_neg,inv_inv]
      have add : l*d+k=m := by rw [←Nat.cast_inj (R:=ℤ),Nat.cast_add,Nat.cast_mul,ek];ring
      rw [mul_right_comm,←pow_add,add]
    rw [eq]
    have depth := g.depth.pow d
    unfold projected0
    split
    · next small =>
        have k0 : k=0 := by rw [←Int.natCast_eq_zero,ek,dc,mul_neg];linarith [small.1]
        rw [k0,pow_zero,mul_one]
        exact (img.mul depth).mul im
    · next large =>
        have nk : k≠0 := by
          intro hz
          apply large
          refine ⟨?_,hc⟩
          rw [dc,mul_neg,hz,Nat.cast_zero] at ek
          linarith
        obtain ⟨y,ry,_⟩ := img
        obtain ⟨v,rv,_⟩ := im
        obtain ⟨w,rw',_⟩ := depth
        have red := (ry.mul (rw'.mul (g.tm.pow k))).mul rv
        rw [zero_pow nk,mul_zero,mul_zero,zero_mul] at red
        exact Image.zero red
  · have hn : c.toNat≠0 := by omega
    have ck : (c.toNat:ℤ)=c := by omega
    unfold projected0
    rw [if_neg (by simp [hc]),←ck,zpow_natCast]
    obtain ⟨y,ry,_⟩ := img
    obtain ⟨v,rv,_⟩ := im
    have red := (ry.mul ((g.tm.pow m).mul (g.um.pow c.toNat))).mul rv
    rw [zero_pow hn,mul_zero,mul_zero,zero_mul] at red
    exact Image.zero red

theorem Fiber.entry (g : Fiber O s t u p q r σ ρ f α l β) (n : ℕ) (a b c d : ℤ)
    (ok : permit0 l (a-count p n 62) (b-count q n 62) (c-count r n 62)=true) :
    Image O ρ (s^a*t^b*u^c*((d:K)*PackT.value σ n))
      ((integer d).mul (projected0 f α l β (a-count p n 62) (b-count q n 62) (c-count r n 62) n)) := by
  have m := g.step n _ _ _ ok _ (g.mono n)
  convert (Image.int g.co d).mul m using 1
  rw [zpow_sub₀ g.ns,zpow_sub₀ g.nt,zpow_sub₀ g.nu]
  have ns := zpow_ne_zero (count p n 62) g.ns
  have nt := zpow_ne_zero (count q n 62) g.nt
  have nu := zpow_ne_zero (count r n 62) g.nu
  field_simp
  ring

theorem Fiber.stream (g : Fiber O s t u p q r σ ρ f α l β) (a b c : ℤ) (m : Raw)
    (ok : see0 l p q r a b c m=true) :
    Image O ρ (s^a*t^b*u^c*m.meaning σ) (castRaw0 l β f α p q r a b c m) := by
  induction m with
  | nil =>
    change Image O ρ (_*(0:K)) (.lit 0)
    rw [mul_zero]
    exact Image.zero (Reduces.zero _)
  | node n d m ih =>
    change (permit0 l (a-count p n 62) (b-count q n 62) (c-count r n 62) && see0 l p q r a b c m)=true at ok
    obtain ⟨l,z⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add]
    exact (g.entry n a b c d l).add (ih z)

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
