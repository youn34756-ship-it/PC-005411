import BitBudget

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def prism (r g k : ℝ) := coords ((1-r)/2+k+g) (1-r) (3/4+k/2)

theorem combineShapes (u v r s g k : ℝ) :
    block u r g + block v s 0 +
      shape (1/2-u-v) ((1/2-u-v)+k) (2*(1/2-u-v)) (3*(1/2-u-v)/2+k/2) =
    prism (r+s) g k := by
  funext T
  rw [prism,byKind,Pi.add_apply,Pi.add_apply]
  simp only [block,shape,lookup]
  split_ifs <;> ring

theorem blockFamily {p q k : ℝ}
    (a : 0≤p) (b : p≤1) (c : 0≤q) (d : q≤1)
    (j : 0≤k) (e : k≤1/2-2*coin p-2*coin q) :
    RealizedAt (prism (lossA p+lossP q) (gainA p) k) 16384 := by
  have t := freeBlock j e (by linarith [coinNonneg a b,coinNonneg c d])
  have v := combineRealizations
    (combineRealizations (andOrBlock a b) (parityBlock c d)) t
  rw [combineShapes] at v
  exact v

theorem gainWidth : 0<gainA (1/256) := gainPositive (by norm_num) (by norm_num)

theorem realizedPrism {r g k : ℝ}
    (a : 1/64≤r) (b : r≤1/32) (c : 0≤g) (d : g≤gainA (1/256))
    (j : 0≤k) (t : k≤1/8) :
    sectionBody (prism r g k) ∧ RealizedAt (prism r g k) 16384 := by
  obtain ⟨p,u,e⟩ := selectGain c d
  have w : 0≤lossA p ∧ lossA p≤r := by
    unfold lossA
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) u.1) (by linarith [u.2])
    nlinarith [u.2,sq_nonneg p]
  obtain ⟨q,v,f⟩ := selectLoss (sub_nonneg.mpr w.2) (by linarith [w.1])
  have z := blockFamily u.1 (by linarith [u.2]) v.1 (by linarith [v.2])
    j (t.trans (budgetLeft u v).1)
  rw [e,f,add_sub_cancel] at z
  exact ⟨⟨subset_closure (show _∈entropic from ⟨16384,z⟩),coordsSection _ _ _,
    coordIngleton.mpr (by linarith)⟩,z⟩

#print axioms combineShapes
#print axioms blockFamily
#print axioms gainWidth
#print axioms realizedPrism
end Spectrum
