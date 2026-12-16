import RotLookup
import Visible13
import Ordered13

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged

set_option maxHeartbeats 40000000
set_option maxRecDepth 80000

theorem checkRot0 (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ) :
    (p.x^2)^5 * rot5 p z e g 0 = row p.c p.M p.t z e (p.x^2) p.y 0 := by
  have hc := p.hc.ne'
  have hu := pow_ne_zero 2 p.hx.ne'
  have hm := Sparse.positiveM p
  have law := p.conic
  simp (config := { decide := true, maxSteps := 400000 }) only [
    rot5,Step.curl,dX,dY,conv,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    add_zero,zero_add,Nat.reduceSub,Nat.reduceAdd,lookup5,showRow0]
  simp (config := { maxSteps := 4900000, decide := true }) only [
    show (4:ℝ)-1=3 by norm_num,
    show (4:ℝ)-2=2 by norm_num,
    show (4:ℝ)-3=1 by norm_num,
    show (5:ℝ)-1=4 by norm_num,
    show (5:ℝ)-2=3 by norm_num,
    show (5:ℝ)-3=2 by norm_num,
    show (5:ℝ)-4=1 by norm_num,
    Nat.reduceSub,Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    Nat.reduceEqDiff,Nat.reduceLeDiff,Pi.zero_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
    Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Finset.range_zero,Finset.sum_empty,add_zero,zero_add,mul_zero,zero_mul,one_mul,mul_one,
    zero_sub,sub_zero,zero_div,neg_zero,zero_pow,one_pow,div_one,pow_one,
    and_true,true_and,false_and,and_false,if_true,if_false,dif_pos,dif_neg,
    Matrix.cons_val_zero',Matrix.cons_val_succ',Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
    cost,Four.magnetic,Step.divide,Step.lift,Step.clip,mag,lin,I20,I22,locV,
    Taylor.target4,fluxVec,setup,Extra.current5,Extra.mass4,
    Step.chart5,Step.desired5,Step.ray5,Step.chart,Step.num,prescribed,
    AtPoint.spin,AtPoint.metric,AtPoint.conn,motion,flow3,pos,rate,locF,locD,trialF,trialD,
    pos5,rate5,block5,rate4,pos4,conv,Finset.sum_range_succ,dX,dY,cross,dot,radial,scale,
    mass,fluxI,current,density,strengthPair,radialTarget,curlTarget,term,form,ψ,c₁,eT,eU,eV]
  simp only [small,quad₀,quad₁,quad₂,normal00,keyValue,
    Cubic.pressure,Cubic.solA,Cubic.solC,Cubic.sola,Cubic.soln,
    pos40T,pos40U,pos40V,pos41T,pos41U,pos41V,pos42T,pos42U,pos42V,pos43T,pos43U,pos43V,pos44T,pos44U,pos44V,rate40T,rate40U,rate40V,rate41T,rate41U,rate41V,rate42T,rate42U,rate42V,rate43T,rate43U,rate43V,rate44T,rate44U,rate44V,
    part0T,part0U,part0V,part1T,part1U,part1V,part2T,part2U,part2V,part3T,part3U,part3V,part4T,part4U,part4V,part5T,part5U,part5V,
    coefL0_0,coefL0_1,coefL0_2,coefL0_3,coefN0_3,coefL0_4,coefN0_4,coefL0_5,coefN0_5,coefL0_6,coefN0_6,coefL0_7,Part.pos,Part.rate,Part.weight,horner,slopeH,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Nat.reduceAdd]
  short_nf p.c p.M p.t (p.x^2) p.y z e hc hm hu law 3

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
