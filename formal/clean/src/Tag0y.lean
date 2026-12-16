import Final0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

def diff (m : Mark Ω B Ψ) (r : Remaining) : ℝ := r.p₂ 0 - m.b*r.p₂ 2/m.a

def tag (m : Mark Ω B Ψ) (r : Remaining) : ℝ := 4*r.p₂ 0 - 2*m.b*r.p₂ 2/m.a - m.b*m.lam

private theorem imaginary {F : Type} [Field F] [CharZero F] (φ : ℝ →+* F)
    {w : F} {c b x y : ℝ} (hc : 0<c) (hb : b≠0) (sq : w^2 = -φ c)
    (f : φ (c*x) = φ (b*y)*w) : x=0 ∧ y=0 := by
  have z : (c*x)^2+(b*y)^2*c=0 := by
    apply φ.injective
    rw [map_add,map_pow,f,mul_pow,map_mul φ ((b*y)^2) c,map_pow,map_zero,sq]
    ring
  have l : 0≤(c*x)^2 := sq_nonneg _
  have t : 0≤(b*y)^2*c := mul_nonneg (sq_nonneg _) hc.le
  have lx : c*x=0 := sq_eq_zero_iff.mp (by linarith only [l,t,z])
  have ly : (b*y)^2*c=0 := by linarith only [l,t,z]
  exact ⟨(mul_eq_zero.mp lx).resolve_left hc.ne',
    (mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ly).resolve_right hc.ne'))).resolve_left hb⟩

theorem label_eq (v : Equal0v.Stationary h r O co w x 0)
    (n : ℝ) (hn : 2*x=putConstant co (n:ℂ)*w) :
    diff m r=n ∧ r.p₂ 1=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  let c := m.a*m.b
  have sq : w^2= -φ c := by
    change w^2= -putConstant co ((m.a*m.b:ℝ):ℂ)
    rw [Complex.ofReal_mul]
    exact v.base.sq
  have s := sq
  rw [show c=m.a*m.b by rfl,map_mul] at s
  change 2*x=φ n*w at hn
  have ev : φ m.b*(φ m.a*φ (r.p₂ 0)-φ m.b*φ (r.p₂ 2)-φ (r.p₂ 1)*w)+
           2*w*x+2*0^2*w*(4*x-w)=0 := v.even
  have f : φ (c*(diff m r-n))=φ (m.b*r.p₂ 1)*w := by
    dsimp only [diff,c]
    simp only [map_sub,map_mul,map_div₀]
    have z := div_mul_cancel₀ (φ m.b*φ (r.p₂ 2)) ((map_ne_zero φ).mpr m.a_ne)
    linear_combination ev - w*hn - φ n*s - φ m.b*z
  obtain ⟨ed,eq⟩ := imaginary φ m.laws.elliptic
    (right_ne_zero_of_mul m.laws.elliptic.ne') sq f
  exact ⟨sub_eq_zero.mp ed,eq⟩

theorem labels (v : Equal0v.Stationary h r O co w x 0) (q : x=w ∨ 2*x=w) :
    r.p₂ 1=0 ∧ (diff m r=2 ∨ diff m r=1) ∧ 2*x=putConstant co (diff m r:ℂ)*w := by
  rcases q with hx|hx
  · have j : 2*x=putConstant co ((2:ℝ):ℂ)*w := by rw [Complex.ofReal_ofNat,map_ofNat,hx]
    obtain ⟨ed,eq⟩ := label_eq v 2 j
    exact ⟨eq,.inl ed,by rw [ed];exact j⟩
  · have j : 2*x=putConstant co ((1:ℝ):ℂ)*w := by rw [Complex.ofReal_one,map_one,one_mul,hx]
    obtain ⟨ed,eq⟩ := label_eq v 1 j
    exact ⟨eq,.inr ed,by rw [ed];exact j⟩

theorem strong_tag (pr : profile m r) : tag m r = 12*diff m r-22 := by
  unfold profile at pr
  dsimp only at pr
  unfold tag diff
  rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring]
  linarith only [pr.2.1,pr.2.2]

theorem conflict (td : Tangent h r) (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O)
    (it : torque h∈O) (pr : profile m r) (hg : tag m r=74/19) : False := by
  obtain ⟨w,x,t,p,v,_,_,_,_,_,ti,q,_⟩ := td O co out ix
  have ht := ti.mp it
  subst t
  obtain ⟨_,hd,_⟩ := labels v (q rfl).1
  have j := strong_tag pr
  rcases hd with hd|hd <;> linarith only [j,hd,hg]

end QSR.Integration.Ord.AxisField.Lower.Bound0y
