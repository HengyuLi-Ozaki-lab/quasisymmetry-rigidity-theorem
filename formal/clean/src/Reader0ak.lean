import Subst0ak
import Packet0ak

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

structure Live (h : Ready u m) (O : ValuationSubring K) (r : Remaining)
    (s t z i : K) (ρ : ℕ → ResidueField O) : Prop where
  rot : Rotation h i
  van : m.lam=0
  table : Table O s t z 3 (tag h r i) ρ
  ri : Reduces O i (ρ 13)

variable {r : Remaining} {ρ : ℕ → ResidueField O} {x y : Packet}

def Read (h : Ready u m) (O : ValuationSubring K) (r : Remaining) (s t z i : K)
    (ρ : ℕ → ResidueField O) (x : Packet) : Prop :=
  Reduces O (s^(10:ℤ)*t^(-1:ℤ)*z^(-1:ℤ)*(pval (focus h r) x.p+
    (pval (tag h r i) x.a+i*pval (tag h r i) x.b))) (eval ρ x.out)

theorem packet_test (ctx : Live h O r s t z i ρ) (test : x.test=true) :
    Read h O r s t z i ρ x := by
  letI : CharZero (ResidueField O) := ctx.table.co.characteristic
  obtain ⟨keep,rest⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨re,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨im,exactout⟩ := Bool.and_eq_true_iff.mp rest
  have g := ctx.table
  have val := (legal_eval g.nz ctx.rot.sq (plug_valid ctx.rot r ctx.van) x.p keep).add
    (readPair (i:=i) _ g.nz x.a x.b)
  obtain ⟨u,v,hu,hv,eq⟩ := val
  have z1 := g.run hu re
  have z2 := g.run hv im
  have si : Image O ρ i (.atom 13) := ⟨_,ctx.ri,Correct.atom _ _⟩
  obtain ⟨v₀,red,c⟩ := z1.add (si.mul z2)
  have q := zero_spec ((eval_spec _ g.nzρ x.out).plus c.neg) g.nzρ exactout
  have eqout : eval ρ x.out=v₀ := sub_eq_zero.mp (by rw [sub_eq_add_neg];exact q)
  unfold Read
  rw [eqout,eq]
  convert red using 1
  ring

theorem packet_add (u : Read h O r s t z i ρ x) (v : Read h O r s t z i ρ y) :
    Read h O r s t z i ρ (x.combine y) := by
  unfold Read at *
  change Reduces _ (_*((pval (focus h r) x.p+pval (focus h r) y.p)+
    (pval (tag h r i) x.a+pval (tag h r i) y.a+i*(pval (tag h r i) x.b+
    pval (tag h r i) y.b)))) (eval ρ x.out+eval ρ y.out)
  convert u.add v using 1
  ring

theorem packet_close (ctx : Live h O r s t z i ρ) (test : x.full=true)
    (v : Read h O r s t z i ρ x)
    (sm : Reduces O (s^(10:ℤ)*t^(-1:ℤ)*z^(-1:ℤ)*pval (focus h r) sourceF) 0) :
    model ρ=0 := by
  letI : CharZero (ResidueField O) := ctx.table.co.characteristic
  obtain ⟨p,rest⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨a,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨b,ot⟩ := Bool.and_eq_true_iff.mp rest
  have g := ctx.table
  have na := (map_ne_zero realInclusion).mpr m.a_ne
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nf : basis (focus h r)≠0 := mul_ne_zero (div_ne_zero na (pow_ne_zero 2 nk)) na
  have ep : pval (focus h r) sourceF=pval (focus h r) x.p := by
    rw [←sub_eq_zero,sub_eq_add_neg]
    exact zero_spec ((pval_spec _ nf _).plus (pval_spec _ nf _).neg) nf p
  have ea := zero_spec (pval_spec _ g.nz x.a) g.nz a
  have eb := zero_spec (pval_spec _ g.nz x.b) g.nz b
  unfold Read at v
  rw [ea,eb,mul_zero,add_zero,add_zero,←ep] at v
  have q := zero_spec ((eval_spec _ g.nzρ target).plus (eval_spec _ g.nzρ x.out).neg) g.nzρ ot
  rw [v.unique sm,neg_zero,add_zero] at q
  change (((ρ 11)*((((((30240:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 9)*(((((-((64432:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 9)*((((((53968:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 9)*(((((-((20056:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 9)*((((((3728:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 9)*(((((-((340:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 9)*(((((-((12:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((12:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))+((ρ 10)*(((((-((72:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((412:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))))+((ρ 10)*((((-((5362:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((-((180:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((1814:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))))))+((ρ 10)*(((((33814:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((16918:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((-((240:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((3400:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))))))))+((ρ 10)*((((-((106468:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((71712:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((22288:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((-((180:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((3256:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))))))))))+((ρ 10)*(((((151940:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((134446:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((59084:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((13654:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((-((72:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((1580:ℕ):ResidueField O)*(ρ 2))*(ρ 13)))))))))))))))+((ρ 10)*((((-((86248:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((96880:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((55918:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((18010:ℕ):ResidueField O)*(ρ 2))*(ρ 13))+((ρ 10)*((((-((3262:ℕ):ResidueField O))*(ρ 2))*(ρ 13))+((ρ 10)*(((((-((12:ℕ):ResidueField O))*(ρ 2))*(ρ 13))*(ρ 10))+((((310:ℕ):ResidueField O)*(ρ 2))*(ρ 13))))))))))))))))+((ρ 12)*((((((-((1296:ℕ):ResidueField O))*((ρ 2)^2))*(ρ 6))+(((1272:ℕ):ResidueField O)*((ρ 2)^2)))+(((((648:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))+((ρ 10)*(((((((2712:ℕ):ResidueField O)*((ρ 2)^2))*(ρ 6))-(((3126:ℕ):ResidueField O)*((ρ 2)^2)))-(((((1356:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))+((ρ 10)*((((((-((2000:ℕ):ResidueField O))*((ρ 2)^2))*(ρ 6))+(((2731:ℕ):ResidueField O)*((ρ 2)^2)))+(((((1000:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))+((ρ 10)*(((((((708:ℕ):ResidueField O)*((ρ 2)^2))*(ρ 6))-(((977:ℕ):ResidueField O)*((ρ 2)^2)))-(((((354:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))+((ρ 10)*((((((-((136:ℕ):ResidueField O))*((ρ 2)^2))*(ρ 6))+(((71:ℕ):ResidueField O)*((ρ 2)^2)))+(((((68:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))+((ρ 10)*(((((((12:ℕ):ResidueField O)*((ρ 2)^2))*(ρ 6))-((((6:ℕ):ResidueField O)*((ρ 2)^2))*(ρ 10)))+(((35:ℕ):ResidueField O)*((ρ 2)^2)))-(((((6:ℕ):ResidueField O)*(ρ 2))*(ρ 3))*(ρ 8)))))))))))))))/((2:ℕ):ResidueField O)=0 at q
  simpa only [model,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using q

end QSR.Integration.Ord.AxisField.Lower.Four0ak
