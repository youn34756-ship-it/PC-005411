import GeneratedSet

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def limitP (r : ℝ) := min (r/4) (1/256)
def reach (r : ℝ) := 1/2-2*coin (limitP r)-2*coin (r/2)

theorem coinOrder {p q : ℝ} (a : 0≤p) (b : p≤q) (c : q≤1/2) : coin p≤coin q :=
  div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn
    ⟨a,by linarith⟩ ⟨a.trans b,by linarith⟩ b) basePos.le

theorem taperWidth {r : ℝ} (a : 0<r) (b : r≤1/32) :
    0<gainA (limitP r) ∧ 1/8≤reach r := by
  have u : limitP r∈Set.Icc (0:ℝ) (1/256) :=
    ⟨le_min (by linarith) (by norm_num),min_le_right _ _⟩
  exact ⟨gainPositive (lt_min (by linarith) (by norm_num)) (by linarith [u.2]),
    (budgetLeft u (show r/2∈Set.Icc (0:ℝ) (1/64) from ⟨by linarith,by linarith⟩)).1⟩

theorem taper {r g k : ℝ} (a : 0≤r) (b : r≤1/32)
    (d : g≤gainA (limitP r)) (t : k≤reach r) :
    (sectionBody (prism r g k) ∧ prism r g k∈entropic) ↔ 0≤g ∧ 0≤k := by
  constructor
  · exact fun ⟨u,_⟩ => ⟨(necessary u).2.1,(necessary u).1⟩
  rintro ⟨c,j⟩
  have u : 0≤limitP r := le_min (by linarith) (by norm_num)
  obtain ⟨p,v,e⟩ := intermediate_value_Icc u gainContinuous.continuousOn
    (show g∈Set.Icc (gainA 0) (gainA (limitP r)) from ⟨by simpa [gainA,coin] using c,d⟩)
  have x : limitP r≤r/4 := min_le_left _ _
  have w : 0≤lossA p ∧ lossA p≤r := by
    unfold lossA
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) v.1) (by linarith [v.2])
    nlinarith [v.2,sq_nonneg p]
  obtain ⟨q,z,f⟩ := intermediate_value_Icc (show 0≤r/2 by linarith) lossContinuous.continuousOn
    (show r-lossA p∈Set.Icc (lossP 0) (lossP (r/2)) by
      refine ⟨by simpa [lossP,coin] using sub_nonneg.mpr w.2,?_⟩
      apply le_trans _ (lossCompare (by linarith) (by linarith))
      unfold lossA at w ⊢
      nlinarith [w.1])
  have m := blockFamily v.1 (by linarith [v.2]) z.1 (by linarith [z.2]) j
    (t.trans (by unfold reach;linarith [coinOrder v.1 v.2 (by linarith),coinOrder z.1 z.2 (by linarith)]))
  rw [e,f,add_sub_cancel] at m
  exact ⟨⟨subset_closure (show _∈entropic from ⟨16384,m⟩),coordsSection _ _ _,
    coordIngleton.mpr (by linarith)⟩,⟨16384,m⟩⟩

theorem reachContinuous : Continuous reach := by
  unfold reach limitP
  have t := coinContinuous
  fun_prop

theorem reachZero : reach 0=1/2 := by norm_num [reach,limitP,coin]

#print axioms coinOrder
#print axioms taperWidth
#print axioms taper
#print axioms reachContinuous
#print axioms reachZero
end Spectrum
