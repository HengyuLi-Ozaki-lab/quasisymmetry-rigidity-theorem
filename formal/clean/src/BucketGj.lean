import LayerGj
import FaultGj
import EvalGj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3700000000
set_option maxRecDepth 260000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open FastGg.Taylor TenJet
variable {s : K} {p : Params}

namespace Bucket

variable {b d : ℕ} {P Q : PackT.Raw} {σ : ℕ → K}
noncomputable def band (i : ℕ) : PackT.Raw → PackT.Raw :=
  @PackT.Raw.rec (fun _=>PackT.Raw) .nil (fun j u _ r=>if i=digit j 1 then .node j u r else r)

theorem bounded (i : ℕ) (v : P.cap b) : (band i P).cap b := by
  induction P with
  | nil => trivial
  | node j u t ih =>
    change PackT.Raw.cap b (if i=digit j 1 then .node j u (band i t) else band i t)
    split
    · exact ⟨v.1,ih v.2⟩
    exact ih v.2

theorem partition (i : ℕ) (P : PackT.Raw) :
    (drop (i+1) P).meaning σ=(drop i P).meaning σ+(band (i+1) P).meaning σ := by
  induction P with
  | nil => exact (add_zero (0:K)).symm
  | node j u t ih =>
    change PackT.Raw.meaning σ (if i+1<digit j 1 then drop (i+1) t else .node j u (drop (i+1) t))=
      PackT.Raw.meaning σ (if i<digit j 1 then drop i t else .node j u (drop i t))+
      PackT.Raw.meaning σ (if i+1=digit j 1 then .node j u (band (i+1) t) else band (i+1) t)
    split_ifs <;> try omega
    all_goals simp only [PackT.Raw.mn,ih] <;> ring

theorem raise {n : ℕ} (f : Frame O s σ) (i : ℕ) (P Q : PackT.Raw) :
    Small O s n ((band i P).meaning σ*Q.meaning σ-
      (band i P).meaning σ*(drop (n-i) Q).meaning σ) := by
  induction P with
  | nil =>
    change Small _ _ _ (0*_-0*_)
    rw [zero_mul,zero_mul,sub_self];exact Small.zero _ _ _
  | node j u t ih =>
    change Small _ _ _
      (PackT.Raw.meaning σ (if i=digit j 1 then .node j u (band i t) else band i t)*_-
       PackT.Raw.meaning σ (if i=digit j 1 then .node j u (band i t) else band i t)*_)
    split
    · next e =>
      subst i
      rw [PackT.Raw.mn]
      convert ((Small.shift (n:=n) f j (discard _ f Q)).times
        (show (u:K)∈O by simpa only [map_intCast] using f.co (u:ℂ))).add ih using 1
      ring
    exact ih

noncomputable def sum (n : ℕ) (P Q : PackT.Raw) : ℕ → PackT.Raw :=
  @Nat.rec (fun _=>PackT.Raw) ((drop 0 P).fast Q)
    (fun j r=>r.plus ((band (j+1) P).fast (drop (n-(j+1)) Q)))

theorem sum_spec (n : ℕ) (f : Frame O s σ) (hp : P.cap d) (hq : Q.cap b) (le : d+b<65536) (j : ℕ) :
    Small O s n ((drop j P).meaning σ*Q.meaning σ-(sum n P Q j).meaning σ) ∧
       (sum n P Q j).cap (d+b) := by
  induction j with
  | zero =>
    obtain ⟨u,v⟩ := PackT.Raw.fast_spec σ (cap_drop 0 hp) hq le
    refine ⟨?_,v⟩
    rw [←u];exact (sub_self (((drop 0 P).fast Q).meaning σ)).symm ▸ Small.zero O s n
  | succ j ih =>
    obtain ⟨u,v⟩ := PackT.Raw.fast_spec σ (bounded (j+1) hp) (cap_drop (n-(j+1)) hq) le
    refine ⟨?_,PackT.Raw.plus_cap ih.2 v⟩
    change Small O s n (_-PackT.Raw.meaning σ ((sum n P Q j).plus
      ((band (j+1) P).fast (drop (n-(j+1)) Q))))
    rw [PackT.Raw.plus_spec,u,partition,add_mul,add_sub_add_comm]
    exact ih.1.add (raise f (j+1) P Q)

noncomputable def crop (n : ℕ) (P Q : PackT.Raw) := sum n P Q n

theorem cropped (n : ℕ) (f : Frame O s σ) (hp : P.cap d) (hq : Q.cap b) (le : d+b<65536) :
    Small O s n (P.meaning σ*Q.meaning σ-(crop n P Q).meaning σ) ∧ (crop n P Q).cap (d+b) := by
  have m : Q.meaning σ∈O := by
    clear hp hq
    induction Q with
    | nil => exact O.zero_mem
    | node i u Q ih =>
      rw [PackT.Raw.mn]
      exact O.toSubring.add_mem (O.toSubring.mul_mem (by simpa only [map_intCast] using f.co (u:ℂ))
        (O.toSubring.prod_mem (fun j _=>O.pow_mem (f.integral j) _))) ih
  obtain ⟨e,v⟩ := sum_spec n f hp hq le n
  refine ⟨?_,v⟩
  unfold crop
  convert ((discard n f P).times m).add e using 1
  ring

variable {n : ℕ} {y z : K}
noncomputable def product (n : ℕ) (a b : PackT.Data) : PackT.Data :=
  {a.mul b with p := crop n a.p b.p}

theorem product_sound {a b : PackT.Data} (f : Frame O s σ) (x : Correct σ y a)
    (w : Correct σ z b) : ∃ r, Correct σ r (product n a b) ∧ Small O s n (y*z-r) := by
  let d := a.mul b
  let p := crop n a.p b.p
  by_cases ok : d.ok=true
  · have v := x.mul w ok
    simp only [d,PackT.Data.mul,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := v.2.2
    rw [f.bs,one_pow,mul_one] at h
    have nz : (d.s:K)≠0 := Nat.cast_ne_zero.mpr v.1
    have mv : (d.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using f.co ((d.s:ℂ)⁻¹)
    obtain ⟨e,r⟩ := cropped n f (x ok.1.1).2.1 (w ok.1.2).2.1 ok.2
    refine ⟨p.meaning σ/d.s,fun _=>⟨v.1,r,?_⟩,?_⟩
    · change p.meaning σ=p.meaning σ/d.s*(d.s:K)*basis σ^d.d
      rw [f.bs,one_pow,mul_one,div_mul_cancel₀ _ nz]
    · change (a.p.fast b.p).meaning σ=y*z*d.s at h
      rw [← (PackT.Raw.fast_spec σ (x ok.1.1).2.1 (w ok.1.2).2.1 ok.2).1,h] at e
      convert e.times mv using 1
      change y*z-p.meaning σ/d.s=(y*z*d.s-p.meaning σ)*(d.s:K)⁻¹
      field_simp
  · exact ⟨y*z,fun h=>(ok h).elim,by rw [sub_self];exact Small.zero _ _ _⟩

theorem mul {a b : PackT.Data} {f : Frame O s σ} (v : Valid f n y a) (w : Valid f n z b) : Valid f n (y*z) (trim n (product n a b)) := by
  apply Valid.trimmed
  obtain ⟨m,x,e,v⟩ := v
  obtain ⟨h,t,u,w⟩ := w
  have mx : x∈O := by
    have r := O.toSubring.sub_mem m (v.member f)
    rwa [sub_sub_cancel] at r
  obtain ⟨a,r,s₀⟩ := product_sound (n:=n) f e u
  refine ⟨O.toSubring.mul_mem m h,a,r,?_⟩
  convert ((v.times h).add (w.times mx)).add s₀ using 1
  ring

noncomputable def power (n : ℕ) (a : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _=>PackT.Data) (.lit 1) (fun _ u=>trim n (product n a u))
noncomputable def program (ρ : ℕ → PackT.Data) (n : ℕ) : Expr68 → PackT.Data :=
  @Expr68.rec (fun _=>PackT.Data) (fun i=>trim n (ρ i))
    (fun i=>.lit i) (fun _ u=>u.neg) (fun _ _ u v=>trim n (product n u v))
    (fun _ _ u v=>u.plus v) (fun _ j u=>power n u j)

theorem eval {X : ℕ → K} {ρ : ℕ → PackT.Data} {f : Frame O s σ}
    (j : ∀ i, Valid f n (X i) (ρ i)) (t : Expr68) :
    Valid f n (t.read X) (program ρ n t) := by
  induction t with
  | atom i => exact (j i).trimmed
  | lit j => exact Valid.lit f j
  | add _ _ a b => exact a.plus b
  | mul u v a b => exact mul a b
  | neg _ a => exact a.neg
  | pow u j a =>
    change Valid f n ((u.read X)^j) (power n (program ρ n u) j)
    induction j with
    | zero => rw [pow_zero];exact (show Valid f n 1 (.lit 1) by simpa only [Nat.cast_one] using Valid.lit (n:=n) f 1)
    | succ j ih => rw [pow_succ'];exact mul a ih

end Bucket
end QSR.Integration.Ord.AxisField.Lower.FastGj
