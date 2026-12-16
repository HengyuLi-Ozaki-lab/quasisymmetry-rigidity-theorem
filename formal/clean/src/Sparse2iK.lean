import Radix2iK
noncomputable section
namespace QSR.Integration.RankI
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000000
set_option maxRecDepth 300000

inductive Row
  | nil
  | node (i j k b : ℕ) (n : ℤ) (rest : Row)

namespace Row
noncomputable def key (i j k : ℕ) := 256*i+16*j+k

noncomputable def plus (r : Row) : Row → Row :=
  @Row.rec (fun _ => Row → Row) id
    (fun i j k b n s rs q => @Row.rec (fun _ => Row) (.node i j k b n s)
      (fun x y z d m t rt =>
        if i=x ∧ j=y ∧ k=z then .node i j k (b+d) (n+m) (rs t)
        else if key i j k < key x y z then .node i j k b n (rs (.node x y z d m t))
        else .node x y z d m rt) q) r

noncomputable def shift (i j k b : ℕ) (n : ℤ) : Row → Row :=
  @Row.rec (fun _ => Row) .nil (fun x y z d m _ rt => .node (i+x) (j+y) (k+z) (b*d) (n*m) rt)

noncomputable def mul (r q : Row) : Row :=
  @Row.rec (fun _ => Row) .nil (fun i j k b n _ rs => (shift i j k b n q).plus rs) r

noncomputable def zero : Row → Bool :=
  @Row.rec (fun _ => Bool) true (fun _ _ _ b n _ rs => (n==0) && (decide (b<2^384)) && rs)

end Row

abbrev G := List (ℕ × ℕ × ℕ × ℕ × ℤ)
abbrev U := List (ℕ × ℕ × ℕ × List ℤ)

noncomputable def pack : List ℤ → ℤ := @List.rec ℤ (fun _ => ℤ) 0 (fun n _ z => n+radix*z)
noncomputable def cost : List ℤ → ℕ := @List.rec ℤ (fun _ => ℕ) 0 (fun n _ z => n.natAbs+z)
noncomputable def grow : G → Row :=
  @List.rec _ (fun _ => Row) .nil (fun a _ r => .node a.1 a.2.1 a.2.2.1 a.2.2.2.2.natAbs
    (a.2.2.2.2*radix^a.2.2.2.1) r)
noncomputable def urow : U → Row :=
  @List.rec _ (fun _ => Row) .nil (fun a _ r => .node a.1 a.2.1 a.2.2.1 (cost a.2.2.2) (pack a.2.2.2) r)

noncomputable def goalG : G := [(0,0,2,0,-4),(0,0,2,1,-4),(0,0,2,2,-1),(0,0,3,0,-1)]
noncomputable def goalU (q : List ℤ) : U := [(0,0,0,q)]

noncomputable def certify (g₀ g₁ g₂ g₃ : G) (u₀ u₁ u₂ u₃ : U) (q : List ℤ) :=
  (((((grow g₀).mul (urow u₀)).plus ((grow g₁).mul (urow u₁))).plus
    (((grow g₂).mul (urow u₂)).plus ((grow g₃).mul (urow u₃)))).plus
    ((grow goalG).mul (urow (goalU q)))).zero && !(pack q == 0)

end QSR.Integration.RankI

