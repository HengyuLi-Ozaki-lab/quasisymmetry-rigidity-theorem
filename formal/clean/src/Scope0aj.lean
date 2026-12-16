import Mono0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Triple0ac Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000
attribute [local instance] czW1f

variable {l : ℕ}
variable {O : ValuationSubring K} {s t u : K} {p q r : Weight} {σ : ℕ → K}
variable {ρ : ℕ → ResidueField O} {f : PMap} {α : PackT.Data}


noncomputable def fits (l : ℕ) (a b c : ℤ) : Bool :=
  decide ((l:ℤ)*(-b).toNat+(-c).toNat≤a)
noncomputable def cut (f : PMap) (α : PackT.Data) (l : ℕ) (a b c : ℤ) (n : ℕ) :=
  if a=(l:ℤ)*(-b).toNat+(-c).toNat ∧ b≤0 ∧ c=0 then
    (α.power (-b).toNat).mul (mon f n 62) else PackT.Data.lit 0

theorem Scope.step (g : Scope O s t u p q r σ ρ f α l) (n : ℕ) (a b c : ℤ)
    (ok : fits l a b c=true) (x : K) (im : Image O ρ x (mon f n 62)) :
    Image O ρ (s^a*t^b*u^c*x) (cut f α l a b c n) := by
  have lo := of_decide_eq_true ok
  let i := (-b).toNat
  let j := (-c).toNat
  let d := (a-((l:ℤ)*i+j)).toNat
  have eq : (d:ℤ)=a-((l:ℤ)*i+j) := Int.toNat_of_nonneg (sub_nonneg.mpr lo)
  have b0 : b=(b.toNat:ℤ)-(i:ℤ) := by unfold i;omega
  have c0 : c=(c.toNat:ℤ)-(j:ℤ) := by unfold j;omega
  have a0 : a=(((l*i+j+d:ℕ)):ℤ) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,eq]
    ring
  have mul : s^a*t^b*u^c=(s^l/t)^i*(s/u)^j*s^d*t^b.toNat*u^c.toNat := by
    conv_lhs => rw [a0,b0,c0]
    rw [zpow_natCast,zpow_sub₀ g.nt,zpow_sub₀ g.nu,zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,
      div_pow,div_pow,←pow_mul,pow_add,pow_add]
    ring
  rw [mul]
  have base := g.parent.pow i
  unfold cut
  split
  · next high =>
      have hj : j=0 := by unfold j;omega
      have hd : d=0 := by unfold i j at eq;omega
      rw [hj,hd,show b.toNat=0 by omega,show c.toNat=0 by omega,
        pow_zero,pow_zero,pow_zero,pow_zero,mul_one,mul_one,mul_one,mul_one]
      exact base.mul im
  · next tail =>
      obtain ⟨v,rv,_⟩ := base
      obtain ⟨w,rw',_⟩ := im
      have red := (((((rv.mul (g.tip.pow j)).mul (g.sm.pow d)).mul (g.tm.pow b.toNat)).mul
        (g.um.pow c.toNat)).mul rw')
      apply Image.zero
      have alt : j≠0 ∨ d≠0 ∨ b.toNat≠0 ∨ c.toNat≠0 := by
        by_contra! bad
        apply tail
        unfold i j at eq
        unfold j at bad
        omega
      rcases alt with h|h|h|h <;> simp only [zero_pow h,mul_zero,zero_mul] at red <;> exact red
noncomputable def seek (l : ℕ) (p q r : Weight) (a b c : ℤ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z =>
    fits l (a-count p i 62) (b-count q i 62) (c-count r i 62) && z)

noncomputable def recode (l : ℕ) (f : PMap) (α : PackT.Data) (p q r : Weight) (a b c : ℤ) :
    Raw → PackT.Data :=
  @Raw.rec (fun _ => PackT.Data) (.lit 0) (fun i d _ z =>
    ((integer d).mul (cut f α l (a-count p i 62) (b-count q i 62) (c-count r i 62) i)).plus z)

theorem Scope.entry (g : Scope O s t u p q r σ ρ f α l) (n : ℕ) (a b c d : ℤ)
    (ok : fits l (a-count p n 62) (b-count q n 62) (c-count r n 62)=true) :
    Image O ρ (s^a*t^b*u^c*((d:K)*PackT.value σ n))
      ((integer d).mul (cut f α l (a-count p n 62) (b-count q n 62) (c-count r n 62) n)) := by
  have m := g.step n _ _ _ ok _ (g.mono n)
  convert (Image.int g.co d).mul m using 1
  rw [zpow_sub₀ g.ns,zpow_sub₀ g.nt,zpow_sub₀ g.nu]
  have ns := zpow_ne_zero (count p n 62) g.ns
  have nt := zpow_ne_zero (count q n 62) g.nt
  have nu := zpow_ne_zero (count r n 62) g.nu
  field_simp
  ring

theorem Scope.stream (g : Scope O s t u p q r σ ρ f α l) (a b c : ℤ) (m : Raw)
    (ok : seek l p q r a b c m=true) :
    Image O ρ (s^a*t^b*u^c*m.meaning σ) (recode l f α p q r a b c m) := by
  induction m with
  | nil =>
    change Image O ρ (_*(0:K)) (.lit 0)
    rw [mul_zero]
    exact Image.zero (Reduces.zero _)
  | node n d m ih =>
    change (fits l (a-count p n 62) (b-count q n 62) (c-count r n 62) && seek l p q r a b c m)=true at ok
    obtain ⟨l,z⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add]
    exact (g.entry n a b c d l).add (ih z)


end QSR.Integration.Ord.AxisField.Lower.Double0aj
