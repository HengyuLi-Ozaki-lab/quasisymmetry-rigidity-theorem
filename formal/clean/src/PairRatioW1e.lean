import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B₀ Ψ}
    {h : Ready u₀ mark} {O : ValuationSubring K} {η : K}

theorem inverseW1e {u e : ResidueField O} (a : Pair74 h O η 1 u e) (nu : u ≠ 0) :
    Pair74 h O η 1 u⁻¹ (-u⁻¹^2*e) := by
  obtain ⟨x,mx,ru,re⟩ := a
  rw [one_mul] at ru re
  have r := ru.inv nu
  refine ⟨x⁻¹,inv_mem mx,by rw [one_mul];exact r,?_⟩
  rw [one_mul,Derivation.leibniz_inv,smul_eq_mul]
  convert (r.pow 2).neg.mul re using 1
  ring

theorem divW1e {u e a b : ResidueField O} (p : Pair74 h O η 1 a b)
    (q : Pair74 h O η 1 u e) (nu : u ≠ 0) :
    Pair74 h O η 1 (a/u) (b/u-(a/u)*(e/u)) := by
  convert p.times (inverseW1e q nu) using 1
  simp only [div_eq_mul_inv]
  ring

theorem subW1e {x y a b : ResidueField O} (p : Pair74 h O η 1 x a)
    (q : Pair74 h O η 1 y b) : Pair74 h O η 1 (x-y) (a-b) := by
  simp only [sub_eq_add_neg]
  exact p.add (negPair74 q)

theorem derivRatioW1e (co : ConstantsIn O) {u d f m y z t : ResidueField O}
    (pu : Pair74 h O η 1 u (3*u+d))
    (pd : Pair74 h O η 1 d (4*d+f))
    (pf : Pair74 h O η 1 f (5*f+m))
    (py : Pair74 h O η 1 y (y+z-2*y^2))
    (pz : Pair74 h O η 1 z (2*z+t-3*y*z)) (nu : u ≠ 0) :
    let Z := u/2
    let p := y-1
    let c := p+3+d/u
    let q := y+z-2*y^2
    let Q := t-(3*y-2)*z-(4*y-1)*q
    let e := q+f/u-(d/u)*(d/u-1)
    let E := Q+m/u-(3*d/u-3)*(e-q)-(d/u)*(d/u-1)*(d/u-2)
    Pair74 h O η 1 Z (Z*(c-p)) ∧ Pair74 h O η 1 p q ∧ Pair74 h O η 1 c e ∧
    Pair74 h O η 1 q Q ∧ Pair74 h O η 1 e E := by
  intro Z p c q Q e E
  letI : CharZero (ResidueField O) := co.characteristic
  have one : Pair74 h O η 1 1 0 := by simpa only [map_one] using (Pair74.cst (h:=h) (η:=η) co 1)
  have two : Pair74 h O η 1 2 0 := by simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=η) co 2)
  have three : Pair74 h O η 1 3 0 := by simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=η) co 3)
  have pp : Pair74 h O η 1 p q := by
    convert subW1e py one using 1
    simp [q]
  have pq : Pair74 h O η 1 q Q := by
    convert subW1e (py.add pz) ((py.times py).num 2) using 1 <;>
      simp only [q,Q,Nat.cast_ofNat] <;> ring
  have pr : Pair74 h O η 1 (d/u) (e-q) := by
    convert divW1e pd pu nu using 1
    dsimp only [e]
    field_simp
    ring
  have pc : Pair74 h O η 1 c e := by
    convert (pp.add three).add pr using 1
    ring
  have pf' : Pair74 h O η 1 (f/u) (m/u+(2-d/u)*(f/u)) := by
    convert divW1e pf pu nu using 1
    field_simp
    ring
  have pe : Pair74 h O η 1 e E := by
    convert subW1e (pq.add pf') (pr.times (subW1e pr one)) using 1
    dsimp only [E,e]
    simp only [div_eq_mul_inv]
    ring
  have pZ : Pair74 h O η 1 Z (Z*(c-p)) := by
    convert divW1e pu two (by norm_num) using 1
    dsimp only [Z,c]
    field_simp
    ring
  exact ⟨pZ,pp,pc,pq,pe⟩

end QSR.Integration.Ord.AxisField.Lower

