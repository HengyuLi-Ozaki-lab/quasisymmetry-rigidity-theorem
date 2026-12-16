import AttachAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {R : K} {s : ℂ}
variable {U V W d z a : ResidueField O}

noncomputable def face4 {F : Type} [_root_.Field F] (U V W H A : F) :=
  (-240)*H^2+(6*W-96*V+256*U)*H+V*(W-12*V+32*U)+
    A*(1920*H-32*(64*U-20*V+W))

theorem StrongFourth.reduce (q : StrongFourth h O s) (co : ConstantsIn O)
    (ns : putConstant co s≠0) (nr : R≠0) (sr : Reduces O R 0)
    (rx : Reduces O ((originX h)^2/R) U)
    (rm : Reduces O (originX h*originE h s/R) V)
    (re : Reduces O ((originE h s)^2/R) W)
    (rh : Reduces O (shift h s/R) d)
    (ra : Reduces O (originA h s/R) z) :
    face4 U V W d (z/putConstant co s)=0 := by
  have r := q R nr sr (as_member rx) (as_member rm) (as_member re)
    (as_member rh) (as_member ra)
  let x := originX h
  let H := shift h s
  let E := originE h s
  let A := originA h s
  let S := algebraMap ℂ K s
  have eq : corrected x E H (A/S) / R^2 =
      face4 (x^2/R) (x*E/R) (E^2/R) (H/R) ((A/R)/S) := by
    unfold corrected cone face4
    simp only [div_eq_mul_inv,←inv_pow]
    ring
  have val := (((((CubicI.num O 240).neg).mul (rh.pow 2)).add
    (((((CubicI.num O 6).mul re).sub ((CubicI.num O 96).mul rm)).add
      ((CubicI.num O 256).mul rx)).mul rh)).add
    (rm.mul ((re.sub ((CubicI.num O 12).mul rm)).add ((CubicI.num O 32).mul rx)))).add
    ((ra.div (co.specialize s) ns).mul (((CubicI.num O 1920).mul rh).sub
      ((CubicI.num O 32).mul ((((CubicI.num O 64).mul rx).sub ((CubicI.num O 20).mul rm)).add re))))
  unfold Tiny134 at r
  rw [eq] at r
  exact val.unique r

theorem StrongFourth.ratio (q : StrongFourth h O s) (co : ConstantsIn O)
    (ns : putConstant co s≠0) (chart : Chart h O s)
    (nh : shift h s≠0)
    (rx : Tiny134 O (shift h s) ((originX h)^2))
    (re : Tiny134 O (shift h s) ((originE h s)^2)) :
    ∃ d, Reduces O (shift h s/originA h s) d ∧ (d=0 ∨ putConstant co s*d=8) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let H := shift h s
  let A := originA h s
  by_cases hi : A/H∈O
  · let z : O := ⟨_,hi⟩
    have rr : Reduces O (A/H) (residue O z) := Reduces.self z
    have v := q.reduce co ns nh chart.redH rx (crossTiny rx re) re
      (show Reduces O (H/H) 1 from by rw [div_self nh];exact Reduces.one O) rr
    have eq : 8*residue O z=putConstant co s := by
      unfold face4 at v
      field_simp at v
      linear_combination v/240
    have nz : residue O z≠0 := right_ne_zero_of_mul (show 8*residue O z≠0 from eq ▸ ns)
    have i := rr.inv nz
    rw [inv_div] at i
    refine ⟨_,i,Or.inr ?_⟩
    rw [←eq,mul_inv_cancel_right₀ nz]
  · obtain ⟨e,inv,_,se⟩ := pole_inverse hi
    have i : Reduces O ((A/H)⁻¹) 0 := ⟨e,eq_inv_of_mul_eq_one_left inv,se⟩
    rw [inv_div] at i
    exact ⟨_,i,Or.inl rfl⟩

theorem StrongFourth.slope (q : StrongFourth h O s) (co : ConstantsIn O)
    (ns : putConstant co s≠0) (chart : Chart h O s)
    (wa : Tiny134 O ((originE h s)^2) (originA h s))
    (rh : Tiny134 O ((originE h s)^2) (shift h s))
    (rx : Reduces O (originX h/originE h s) a) :
    a=0 ∨ a=1/4 ∨ a=1/8 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let x := originX h
  let E := originE h s
  have ne : E≠0 := chart.nzE
  have wx : Reduces O (x^2/E^2) (a^2) := by rw [←div_pow];exact rx.pow 2
  have wm : Reduces O (x*E/E^2) a := by rw [sq,mul_div_mul_right _ _ ne];exact rx
  have we : Reduces O (E^2/E^2) 1 := by
    rw [div_self (pow_ne_zero _ ne)];exact Reduces.one O
  have se : Reduces O (E^2) 0 := by simpa only [zero_pow (by decide : 2≠0)] using chart.redE.pow 2
  have v := q.reduce co ns (pow_ne_zero _ ne) se wx wm we rh wa
  have p : a*((4*a-1)*(8*a-1))=0 := by
    unfold face4 at v
    rw [zero_div] at v
    linear_combination v
  rcases mul_eq_zero.mp p with h|h
  · exact Or.inl h
  rcases mul_eq_zero.mp h with h|h
  · right;left;apply (eq_div_iff (by norm_num : (4:ResidueField O)≠0)).mpr
    linear_combination h
  · right;right;apply (eq_div_iff (by norm_num : (8:ResidueField O)≠0)).mpr
    linear_combination h

end QSR.Integration.Ord.AxisField.Lower.OriginAS
