import MaximumBH
import ParameterBH
import InverseBH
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

variable {B0 : ℕ → K}

structure Aligned (O : ValuationSubring K) (σ τ : ℕ → K) : Prop where
  image : ∃ ω : ℕ → K, τ=pointAt ω ∧ ω 0^2= -1 ∧ quad.eval ω=0
  equal : ∀ j, wt j=0 → σ j=τ j
  blank : τ 13=0
  nr : τ 10≠0
  step : Reduces O (τ 10/σ 10) 1
  shift : ∀ θ, (slope σ-slope τ)/θ∈O → Tiny134 O θ ((σ 10-τ 10)/σ 10)
  val : Reduces O (slope τ) (1/4)
  bounded : ∀ j, decode τ j∈O

theorem Incoming.invHalf (s : Incoming h O η σ) :
    ∃ c, Reduces O (half σ) c ∧ c≠0 := by
  letI : CharZero (ResidueField O) := s.st.co.characteristic
  obtain ⟨_,ra,na⟩ := s.st.a
  obtain ⟨_,rt,nt⟩ := s.st.t
  exact ⟨_,((CubicI.num O 2).mul ra).mul rt,
    mul_ne_zero (mul_ne_zero (by norm_num) na) nt⟩

theorem Incoming.decMem (s : Incoming h O η σ) (j : ℕ) : decode σ j∈O := by
  by_cases h : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13
  · rcases h with rfl|rfl|rfl|rfl|rfl
    · exact as_member s.ra
    · obtain ⟨_,r,n⟩ := s.invHalf
      exact as_member (s.st.x.div r n)
    · exact s.iy
    · exact s.iz
    · exact s.ip
  by_cases k : 15≤j ∧ j≤17
  · have d : σ j/σ 10^2∈O := by
      have l := (CutBB.frame_at (squareFrame s.st s.nr s.st.x)).val j (by omega)
      have e : wt j=2 := by unfold wt;split_ifs <;> omega
      rw [e] at l
      exact l
    obtain ⟨_,r,n⟩ := s.invHalf
    rw [dcRest σ j k.1 k.2,rad,div_pow,div_div_eq_mul_div,←div_mul_eq_mul_div]
    exact O.toSubring.mul_mem d (O.pow_mem (as_member r) 2)
  have e : wt j=0 := by unfold wt;split_ifs <;> omega
  rw [decode_common _ _ e]
  exact s.st.mem j

theorem Aligned.scan (a : Aligned O σ τ) (s : Incoming h O η σ) :
    σ=inflate (decode σ) ∧ τ=inflate (decode τ) ∧
    decode σ 0^2= -1 ∧ decode τ 0^2= -1 := by
  obtain ⟨_,ra,na⟩ := s.st.a
  obtain ⟨_,rt,nt⟩ := s.st.t
  have eq0 := a.equal 0 (by decide)
  have eq2 := a.equal 2 (by decide)
  have eq14 := a.equal 14 (by decide)
  have i := s.st.frame.sq
  have j : τ 0^2= -1 := by rw [←eq0,i]
  rw [dc0,dc0]
  exact ⟨recover σ s.nr (ra.nonzero na) (rt.nonzero nt) i,
    recover τ a.nr (eq2 ▸ ra.nonzero na) (eq14 ▸ rt.nonzero nt) j,i,j⟩

theorem Aligned.eqZero (a : Aligned O σ τ) (j : ℕ) (h : wt j=0) :
    decode σ j=decode τ j := by rw [decode_common _ _ h,decode_common _ _ h,a.equal _ h]

theorem Aligned.choose (a : Aligned O σ τ) (s : Incoming h O η σ) :
    ∃ θ, Greatest O θ (decode σ) (decode τ) := by
  refine greatest O s.decMem a.bounded (fun j h => a.eqZero j (by unfold wt; split_ifs <;> omega)) ?_
  intro eq
  obtain ⟨i,j,_⟩ := a.scan s
  have t : σ=τ := i.trans ((congrArg inflate eq).trans j.symm)
  exact s.nu ((congrFun t 13).trans a.blank)

theorem Aligned.scale (a : Aligned O σ τ) (s : Incoming h O η σ)
    (m : Greatest O θ (decode σ) (decode τ)) :
    Common O θ (rad σ/σ 10) (rad τ/σ 10) ∧
    Tiny134 O θ (rad σ/σ 10-rad τ/σ 10) := by
  obtain ⟨_,r,n⟩ := s.invHalf
  have eq : half τ=half σ := by rw [half,←a.equal 2 (by decide),←a.equal 14 (by decide)];rfl
  rw [rad,rad,eq,div_right_comm,div_self s.nr,div_right_comm (τ 10)]
  have p := a.shift θ (m.close 9).diff
  have c := p.mul (as_member (r.inv n))
  rw [sub_div,div_self s.nr,inv_mul_eq_div,sub_div] at c
  have u := (Reduces.one O).div r n
  have v := a.step.div r n
  exact ⟨⟨⟨as_member u,as_member v,as_member c⟩,_,u,v,div_ne_zero one_ne_zero n⟩,c⟩

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
