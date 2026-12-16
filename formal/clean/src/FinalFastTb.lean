import ApplyTb
import CenterGn
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

variable {r : Remaining}

open Bound0y
variable {co : ConstantsIn O} {w₀ x₀ t₀ : ResidueField O}

theorem value_of_fast (st : Equal0v.Stationary h r O co w₀ x₀ t₀)
    {n e : ℝ} (xn : x₀=putConstant co (n:ℂ)*w₀) (te : t₀^2=putConstant co (e:ℂ)) :
    r.p₂ 1=0 ∧ diff m r=2*n+(8*n-2)*e := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  have sq : w₀^2= -φ (m.a*m.b) := by
    change w₀^2= -putConstant co ((m.a*m.b:ℝ):ℂ)
    rw [Complex.ofReal_mul]
    exact st.base.sq
  have j : φ (diff m r-(2*n+(8*n-2)*e))=w₀*φ (r.p₂ 1/m.a) := by
    have a := evenTb st xn
    rw [te,←Complex.ofReal_div] at a
    rw [map_sub,map_add,map_mul,map_ofNat,map_mul,map_sub,map_mul,map_ofNat,map_ofNat]
    exact sub_eq_iff_eq_add'.mpr a
  have q := (div_eq_zero_iff.mp (BoundedGn.imaginary φ m.laws.elliptic sq _ j)).resolve_right m.a_ne
  refine ⟨q,sub_eq_zero.mp (φ.injective ?_)⟩
  rw [j,q,zero_div,map_zero,mul_zero]

def centerTb (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  diff m r≠2 ∧ (diff m r-5)*(diff m r+tbB m r+1)=3

theorem ratio_one (rows : FieldRows h r) (st : Equal0v.Stationary h r O co w₀ w₀ t₀)
    (nt : t₀≠0) :
    r.p₂ 1=0 ∧ centerTb m r ∧ t₀^2=putConstant co (((diff m r-2)/6:ℝ):ℂ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,t,s,rw,rt⟩ := freeTb st nt
  have nz : diff m r+tbB m r+1≠0 := by
    intro z
    have u := s.Force rows
    rw [←Complex.ofReal_add,← Complex.ofReal_one,←Complex.ofReal_add,z,Complex.ofReal_zero,
      mul_zero,Complex.ofReal_one] at u
    exact zero_ne_one u
  let e := (1+(diff m r+tbB m r+1)⁻¹)/2
  have ts : t^2=(e:ℂ) := by
    have i := eq_inv_of_mul_eq_one_left (s.Force rows)
    simp only [e,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_inv,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination i/2
  have te : t₀^2=putConstant co (e:ℂ) := by rw [rt,←map_pow,ts]
  obtain ⟨q,u⟩ := value_of_fast st (n:=1) (by rw [Complex.ofReal_one,map_one,one_mul]) te
  have d : (diff m r-2)/6=e := by linear_combination u/6
  rw [←d] at te
  refine ⟨q,⟨?_,?_⟩,te⟩
  · intro a
    rw [a,sub_self,zero_div,Complex.ofReal_zero,map_zero] at te
    exact (pow_ne_zero 2 nt) te
  have one : (diff m r+tbB m r+1)⁻¹*(diff m r+tbB m r+1)=1 := inv_mul_cancel₀ nz
  unfold e at d
  linear_combination 6*(diff m r+tbB m r+1)*d+3*one

def recordTb (m : Mark Ω B Ψ) (r : Remaining) {F : Type} [Field F]
    (i : ℂ →+* F) (w x t : F) : Prop :=
  (x=w ∧ centerTb m r ∧ t^2=i (((diff m r-2)/6:ℝ):ℂ)) ∨
  (3*x=2*w ∧ t^2= -1 ∧ diff m r= -2) ∨
  (16*x=7*w ∧ t^2=1/32 ∧ diff m r=59/64)

theorem fast (rows : FieldRows h r) (td : Spectrum0x.Tangent h r) (co : ConstantsIn O)
    (out : k h∉O) (ix : X h∈O) (nt : torque h∉O) :
    r.p₂ 1=0 ∧ ∃ w x t, Equal0v.Stationary h r O co w x t ∧ t≠0 ∧
      recordTb m r (putConstant co) w x t := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,_,v,_,_,_,_,_,e,_,z⟩ := td O co out ix
  have nt0 : t≠0 := fun u => nt (e.mpr u)
  have go (q : r.p₂ 1=0) (f : recordTb m r (putConstant co) w x t) :
      r.p₂ 1=0 ∧ ∃ w x t, Equal0v.Stationary h r O co w x t ∧ t≠0 ∧
        recordTb m r (putConstant co) w x t := ⟨q,w,x,t,v,nt0,f⟩
  rcases z nt0 with y|⟨s,y|y⟩
  · subst x
    obtain ⟨q,j,p⟩ := ratio_one rows v nt0
    exact go q (.inl ⟨rfl,j,p⟩)
  · have b : t^2=1/32 := by
      apply mul_right_cancel₀ v.base.nw
      linear_combination s/2-9*y/32
    obtain ⟨q,d⟩ := value_of_fast v (n:=7/16) (e:=1/32) (by
      rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,map_div₀,map_ofNat,map_ofNat]
      linear_combination y/16) (by
        rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,map_div₀,map_one,map_ofNat,b])
    exact go q (.inr (.inr ⟨y,b,by rw [d];norm_num⟩))
  have b : t^2= -1 := by
    apply mul_right_cancel₀ v.base.nw
    linear_combination s/2-3*y/2
  obtain ⟨q,d⟩ := value_of_fast v (n:=2/3) (e:=-1) (by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,map_div₀,map_ofNat,map_ofNat]
    linear_combination y/3) (by rw [Complex.ofReal_neg,Complex.ofReal_one,map_neg,map_one,b])
  exact go q (.inr (.inl ⟨y,b,by rw [d];norm_num⟩))

end QSR.Integration.Ord.AxisField.Lower.FastGe
