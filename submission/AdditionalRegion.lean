import OriginalSection

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Each pair of independent entropy budgets gives a rectangular region.
    No monotonicity assumption about gainA or lossP is required. -/
theorem budgetBox {u v r g k : ℝ}
    (a : 0≤u) (b : u≤1/2) (c : 0≤v) (d : v≤1/2)
    (lo : lossA u≤r) (hi : r≤lossP v)
    (j : 0≤g) (e : g≤gainA u)
    (m : 0≤k) (w : k≤1/2-2*coin u-2*coin v) :
    original (prism r g k) ∧ RealizedAt (prism r g k) 16384 := by
  obtain ⟨p,q,f⟩ := intermediate_value_Icc a gainContinuous.continuousOn
    (show g∈Icc (gainA 0) (gainA u) from ⟨by simpa [gainA,coin] using j,e⟩)
  have y : 0≤lossA p ∧ lossA p≤r := by
    unfold lossA at *
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) q.1) (by linarith [q.2]),?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr q.2) (show 0≤1-u-p by linarith [q.2])]
  obtain ⟨t,o,l⟩ := intermediate_value_Icc c lossContinuous.continuousOn
    (show r-lossA p∈Icc (lossP 0) (lossP v) from
      ⟨by simpa [lossP,coin] using sub_nonneg.mpr y.2,by linarith [y.1]⟩)
  have h := blockFamily q.1 (by linarith [q.2]) o.1 (by linarith [o.2]) m
    (by linarith [coinOrder q.1 q.2 b,coinOrder o.1 o.2 d])
  rw [f,l,add_sub_cancel] at h
  rw [sameBody]
  exact ⟨⟨subset_closure (show _∈entropic from ⟨16384,h⟩),coordsSection _ _ _,
    coordIngleton.mpr (by linarith)⟩,h⟩

theorem extendedWidth : 0<gainA (1/512) := gainPositive (by norm_num) (by norm_num)

theorem extendedBox {r g k : ℝ} (a : 1/128≤r) (b : r≤31/256)
    (c : 0≤g) (d : g≤gainA (1/512)) (h : 0≤k) (e : k≤5/256) :
    original (prism r g k) ∧ RealizedAt (prism r g k) 16384 := by
  apply budgetBox (u:=1/512) (v:=1/32) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ _ c d h
  · have p := coinUpper 9 (show (0:ℝ)≤1/512 by norm_num) (by norm_num) (by norm_num)
    have q := coinUpper 5 (show (0:ℝ)≤1/32 by norm_num) (by norm_num) (by norm_num)
    norm_num at p q
    linarith
  · exact le_trans (by norm_num [lossA]) a
  exact b.trans ((show (31:ℝ)/256≤lossA (1/32) by norm_num [lossA]).trans
    (lossCompare (by norm_num) (by norm_num)))
#print axioms budgetBox
#print axioms extendedWidth
#print axioms extendedBox
end Spectrum.Sheets

