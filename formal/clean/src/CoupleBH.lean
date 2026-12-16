import InvertBH
import AlignedBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}

variable {v u' : ℕ → K}

noncomputable def valForm (p : Triple) : Form65 :=
  .add (.add p.e (.mul (.atom 10) p.l)) (.mul (powHW1j (.atom 10) 2) p.q)

theorem valRead (p : Triple) (v : ℕ → K) : (valForm p).eval v=p.val v := by
  simp only [valForm,Triple.val,add_evalHW1j,mul_evalHW1j,atom_evalHW1j,powHW1j_eval]

theorem inflateDiv (j : ℕ) (v : ℕ → K) (ρ : K) :
    inflate v j/ρ^wt j=(v 10/ρ)^wt j*(valForm (lane j)).eval v := by
  rw [valRead,inflate,div_pow,div_mul_eq_mul_div]

theorem Lens.divide (a : Lens O ρ θ σ τ v u') (j : ℕ) :
    Near O θ (σ j/ρ^wt j) (τ j/ρ^wt j) := by
  rw [a.actual,a.ref,inflateDiv,inflateDiv]
  exact (a.units.near.pow _).mul (a.bound _)

theorem Lens.couple (a : Lens O ρ θ σ τ v u') (n : ρ≠0) (r : Reduces O ρ 0)
    (sq : σ 0^2= -1) (sq' : τ 0^2= -1)
    (e : ∃ ω : ℕ → K, τ=pointAt ω ∧ ω 0^2= -1 ∧ quad.eval ω=0) :
    Coupled O ρ θ σ τ := by
  refine ⟨⟨n,r,one_ne_zero,O.one_mem,sq,sq',fun j _ => ?_⟩,e,fun j => ?_⟩
  · rw [one_pow,one_mul]
    exact a.divide j
  · have h := (a.divide j).mul (Near.same (O.pow_mem (as_member r) (wt j)))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ n),div_mul_cancel₀ _ (pow_ne_zero _ n)] at h

theorem vdSmall (co : ConstantsIn O) (p : Reduces O (slope σ) (1/4)) :
    Reduces O (vd.eval (decode σ)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  rw [vd,add_evalHW1j,mul_evalHW1j,atom_evalHW1j,dc9,lit_evalHW1j,lit_evalHW1j]
  norm_num
  convert ((CubicI.num O 4).mul p).add ((Reduces.one O).neg) using 1 <;> norm_num

theorem Aligned.lens (a : Aligned O σ τ) (s : Incoming h O η σ)
    (m : Greatest O θ (decode σ) (decode τ)) :
    Lens O (σ 10) θ σ τ (decode σ) (decode τ) := by
  obtain ⟨i,j,k,l⟩ := a.scan s
  exact ⟨i,j,m.close,k,l,(a.scale s m).1,vdSmall s.st.co s.ra,vdSmall s.st.co a.val⟩

theorem Aligned.profiles (a : Aligned O σ τ) (s : Incoming h O η σ) :
    Profiles O θ (decode σ) (decode τ) := by
  obtain ⟨_,rw,nw⟩ := s.hw
  obtain ⟨_,ra,na⟩ := s.st.a
  obtain ⟨_,rt,nt⟩ := s.st.t
  refine ⟨a.eqZero _ (by decide),a.eqZero _ (by decide),a.eqZero _ (by decide),
    a.eqZero _ (by decide),a.eqZero _ (by decide),?_,?_,?_⟩
  · rw [dc1,←a.equal 1 (by decide)]
    exact ⟨_,rw,nw⟩
  · rw [dc2,dc2];exact Common.repeated ra (a.equal _ (by decide)).symm na
  · rw [dc14,dc14];exact Common.repeated rt (a.equal _ (by decide)).symm nt

theorem Aligned.makeSource (a : Aligned O σ τ) (s : Incoming h O η σ)
    (m : Greatest O θ (decode σ) (decode τ)) : Source O (σ 10) θ σ τ := by
  letI : CharZero (ResidueField O) := s.st.co.characteristic
  have l := a.lens s m
  have c := l.couple s.nr s.st.x s.st.frame.sq (by rw [←a.equal 0 (by decide)]; exact s.st.frame.sq) a.image
  obtain ⟨_,ri,ni⟩ := s.st.i
  obtain ⟨_,ra,na⟩ := s.st.a
  obtain ⟨t,rt,nt⟩ := s.st.t
  refine ⟨c,s.st.co,s.raw θ m.nt ?_,⟨l.divide 9,?_⟩,
    Common.repeated ri (a.equal 0 (by decide)).symm ni,
    Common.repeated ra (a.equal 2 (by decide)).symm na,
    Common.repeated rt (a.equal 14 (by decide)).symm nt⟩
  · have b := (l.divide 13).diff
    rwa [show wt 13=1 from rfl,pow_one,a.blank,zero_div,sub_zero] at b
  · have v := s.ra.div rt nt
    rw [div_right_comm,mul_div_cancel_right₀ _ (rt.nonzero nt)] at v
    have r : Reduces O (τ 14) t := by rw [←a.equal 14 (by decide)]; exact rt
    have z := a.val.div r nt
    rw [slope,div_right_comm,mul_div_cancel_right₀ _ (r.nonzero nt)] at z
    have w := z.mul (a.step.pow 2)
    rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ a.nr),one_pow,mul_one] at w
    exact ⟨_,v,w,div_ne_zero (by norm_num) nt⟩

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
