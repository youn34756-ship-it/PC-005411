import TwoBlocks

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

theorem gainPositive {p : ℝ} (a : 0<p) (b : p<1) : 0<gainA p := by
  let L := pairLaw a.le b.le
  obtain ⟨u,v,_⟩ := outputMass a.le b.le
  obtain ⟨m,h⟩ := independentBound L bothOn oneOn
  have w : bits L (joinVar bothOn oneOn)<bits L bothOn + bits L oneOn := by
    apply m.lt_of_ne
    intro e
    have t := h e true false
    have j : wt L (joinVar bothOn oneOn) (true,false)=0 := by
      simp [wt,joinVar,sum_filter,Fintype.sum_prod_type,bothOn,oneOn]
    have g := wtSum L oneOn
    rw [Fintype.sum_bool,v] at g
    rw [j,u] at t
    have d : 0<wt L oneOn false := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr b.ne)]
    exact (mul_pos (mul_pos a a) d).ne t
  unfold L at w
  rw [binaryBits _ bothOn,binaryBits _ oneOn,u,v,andOrCost] at w
  exact sub_pos.mpr w

theorem lossCompare {p : ℝ} (a : 0≤p) (b : p≤1) : lossA p ≤ lossP p := by
  have t : ∀ v w, joinVar bothOn oneOn v = joinVar bothOn oneOn w →
      parityBit v = parityBit w := by decide
  have v := (bitOrder (pairLaw a b) t).1
  rw [binaryBits,(outputMass a b).2.2,andOrCost] at v
  change coin (2*p*(1-p))≤_ at v
  unfold lossA lossP
  linarith

theorem coinContinuous : Continuous coin :=
  Real.binEntropy_continuous.div_const _

theorem gainContinuous : Continuous gainA := by
  unfold gainA
  have e := coinContinuous
  fun_prop

theorem lossContinuous : Continuous lossP := by
  unfold lossP
  have e := coinContinuous
  fun_prop

theorem selectGain {g : ℝ} (p : 0≤g) (q : g≤gainA (1/256)) :
    ∃ u ∈ Set.Icc (0:ℝ) (1/256), gainA u=g := by
  apply intermediate_value_Icc (by norm_num) gainContinuous.continuousOn
  exact ⟨by simpa [gainA,coin] using p,q⟩

theorem selectLoss {r : ℝ} (p : 0≤r) (q : r≤1/32) :
    ∃ u ∈ Set.Icc (0:ℝ) (1/64), lossP u=r := by
  apply intermediate_value_Icc (by norm_num) lossContinuous.continuousOn
  refine ⟨by simpa [lossP,coin] using p,?_⟩
  apply q.trans
  apply le_trans _ (lossCompare (by norm_num) (by norm_num))
  norm_num [lossA]

#print axioms gainPositive
#print axioms lossCompare
#print axioms coinContinuous
#print axioms gainContinuous
#print axioms lossContinuous
#print axioms selectGain
#print axioms selectLoss
end Spectrum
