import PrepareAS
import LawsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 460000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

noncomputable def shape (σ : ℕ → K) (V x y H u Y L J : K) (j : ℕ) : K :=
  if j=9 then V else if j=10 then x else if j=11 then y else
  if j=12 then H else if j=13 then u else if j=15 then Y else
  if j=16 then L else if j=17 then J else σ j

noncomputable def chartSlots (σ : ℕ → K) (S T A Z P q Q N M U : K) :=
  let e := S*T*Z/4
  shape σ (A/(S*T)) (P+2) (q-2*(P+2)) (e-N) (Z/4)
    (Q-2*q) ((2-N)*e-M) (((2-N)^2-M)*e-U)

variable {σ : ℕ → K} {S T A Z p q Q n M U : K}

structure Old (σ : ℕ → K) (S T A Z p q Q n M U : K) : Prop where
  sign : 2*σ 2*σ 0=S
  temp : σ 14=T
  amp : σ 9=A
  inv : σ 13=Z
  one : σ 15=1
  pp : σ 10=p
  qq : σ 11=q+2*p^2
  rr : σ 12=Q+7*p*q+6*p^3
  d1 : σ 16=n-p
  d2 : σ 17=M-q+n*(n-p)
  d3 : σ 18=U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))

theorem Old.read (r : Old σ S T A Z p q Q n M U) (ns : S≠0) (nt : T≠0) :
    let τ := chartSlots σ S T A Z p q Q n M U
    (fun j => (substJet j).eval τ)=σ := by
  intro τ
  funext j
  have eqs : 2*τ 2*τ 0=S := r.sign
  have eqt : τ 14=T := r.temp
  have step : τ 9=A/(S*T) := rfl
  have p0 : τ 10=p+2 := rfl
  have q0 : τ 11=q-2*(p+2) := rfl
  have H : τ 12=S*T*Z/4-n := rfl
  have Z0 : τ 13=Z/4 := rfl
  have Y : τ 15=Q-2*q := rfl
  have L : τ 16=(2-n)*(S*T*Z/4)-M := rfl
  have J : τ 17=((2-n)^2-M)*(S*T*Z/4)-U := rfl
  by_cases h9 : j=9
  · subst j;rw [oldSlot9,step,r.amp,eqt]
    calc
      _ = (A/(S*T))*(S*T) := by linear_combination (A/(S*T))*T*eqs
      _ = A := div_mul_cancel₀ _ (mul_ne_zero ns nt)
  by_cases h10 : j=10
  · subst j;rw [oldSlot10,p0,r.pp];ring
  by_cases h11 : j=11
  · subst j;rw [oldSlot11,p0,q0,r.qq];ring
  by_cases h12 : j=12
  · subst j;rw [oldSlot12,p0,q0,Y,r.rr];ring
  by_cases h13 : j=13
  · subst j;rw [oldSlot13,Z0,r.inv];ring
  by_cases h15 : j=15
  · subst j;rw [oldSlot15,r.one]
  by_cases h16 : j=16
  · subst j;rw [oldSlot16,H,p0,Z0,r.d1,eqt,←eqs];ring
  by_cases h17 : j=17
  · subst j;rw [oldSlot17,L,H,p0,q0,Z0,r.d2,eqt,←eqs];ring
  by_cases h18 : j=18
  · subst j;rw [oldSlot18,J,L,Y,H,p0,q0,Z0,r.d3,eqt,←eqs];ring
  simp only [substJet,τ,chartSlots,shape,h9,h10,h11,h12,h13,h15,h16,h17,h18,if_false,atom_evalHW1j]

noncomputable def D (η x : K) := η*δ x

theorem D_mul (η x y : K) : D η (x*y) = D η x*y+x*D η y := by
  unfold D
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring

theorem D_add (η x y : K) : D η (x+y) = D η x+D η y := by
  unfold D;rw [map_add,mul_add]

theorem D_sub (η x y : K) : D η (x-y) = D η x-D η y := by
  unfold D;rw [map_sub,mul_sub]

theorem D_num (η : K) (n : ℕ) : D η (n:K)=0 := by
  unfold D;rw [Derivation.map_natCast,mul_zero]

theorem D_const (η : K) (x : ℂ) : D η (algebraMap ℂ K x)=0 := by
  unfold D;rw [Derivation.map_algebraMap,mul_zero]

theorem D_inv (η z : K) : D η z⁻¹= -(z⁻¹^2)*D η z := by
  unfold D;rw [Derivation.leibniz_inv,smul_eq_mul];ring

theorem D_div4 (η z : K) : D η (z/4)=D η z/4 := by
  have f : D η 4=0 := D_num η 4
  rw [div_eq_mul_inv,div_eq_mul_inv,D_mul,D_inv,f]
  ring

structure Laws (σ : ℕ → K) (η S T A Z p q Q n M U : K) : Prop where
  ext : Old σ S T A Z p q Q n M U
  ns : S≠0
  nt : T≠0
  az : A*Z=η
  fix : ∀ j, j<9 → j≠1 → D η (σ j)=0
  ww : D η (σ 1)=η*σ 19
  s : D η S=0
  t : D η T=(2-p)*T
  aa : D η A=(n-2*p)*A
  zz : D η Z=(p-n)*Z
  pp : D η p=q
  qq : D η q=Q
  nn : D η n=M
  mm : D η M=U

variable {η : K}

theorem Laws.calculus (r : Laws σ η S T A Z p q Q n M U) :
    let τ := chartSlots σ S T A Z p q Q n M U
    (∀ j, j<15 → η*δ (τ j)=(velocity j).eval τ) ∧ η*δ (τ 16)=τ 17 := by
  intro τ
  have eqs : 2*τ 2*τ 0=S := r.ext.sign
  have eqt : τ 14=T := r.ext.temp
  have step : τ 9=A/(S*T) := rfl
  have p0 : τ 10=p+2 := rfl
  have q0 : τ 11=q-2*(p+2) := rfl
  have H : τ 12=S*T*Z/4-n := rfl
  have Z0 : τ 13=Z/4 := rfl
  have Y : τ 15=Q-2*q := rfl
  have L : τ 16=(2-n)*(S*T*Z/4)-M := rfl
  have J : τ 17=((2-n)^2-M)*(S*T*Z/4)-U := rfl
  have hh : D η (S*T*Z/4)=(2-n)*(S*T*Z/4) := by
    rw [D_div4,D_mul,D_mul,r.s,r.t,r.zz];ring
  have two : D η 2=0 := D_num η 2
  have dv : D η (A/(S*T))=(n-p-2)*(A/(S*T)) := by
    have ns := r.ns
    have nt := r.nt
    rw [div_eq_mul_inv,D_mul,r.aa,D_inv,D_mul,r.s,r.t]
    field_simp
    <;> ring
  have link : τ 9*(S*T)=A := by rw [step,div_mul_cancel₀ _ (mul_ne_zero r.ns r.nt)]
  constructor
  · intro j hj
    change D η (τ j)=_
    by_cases lo : j<9
    · by_cases one : j=1
      · subst j;rw [velocitySlot1,show τ 1=σ 1 from rfl,r.ww,eqt,Z0,show τ 19=σ 19 from rfl]
        rw [←r.az]
        linear_combination -τ 9*T*Z*σ 19*eqs-Z*σ 19*link
      · have F := r.fix j lo one
        interval_cases j <;> first | exact F | exact False.elim (one rfl)
    have hj9 : 9 ≤ j := by omega
    interval_cases j
    · rw [velocitySlot9,step,p0,H,Z0,eqt,dv,←eqs];ring
    · rw [velocitySlot10,p0,q0,D_add,r.pp,two];ring
    · rw [velocitySlot11,q0,Y,D_sub,D_mul,D_add,r.pp,r.qq,two];ring
    · rw [velocitySlot12,H,L,D_sub,hh,r.nn]
    · rw [velocitySlot13,H,Z0,p0,eqt,D_div4,r.zz,←eqs];ring
    · rw [velocitySlot14,eqt,p0,r.t];ring
  · change D η (τ 16)=τ 17
    rw [L,J,D_sub,D_mul,D_sub,two,r.nn,hh,r.mm];ring

end QSR.Integration.Ord.AxisField.Lower.OriginAS
