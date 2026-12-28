import AdditionalRegion

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scaling is performed only in the closure. -/
theorem interpolateXor {r g k t : ℝ} (p : prism r g k ∈ entropic)
    (j : 0≤g) (m : 0≤t) (a : t≤1) :
    original (prism ((1-t)/2+t*r) (t*g) (t*k)) := by
  rw [sameBody]
  refine ⟨?_,coordsSection _ _ _,coordIngleton.mpr (by linarith [mul_nonneg m j])⟩
  have u := entropicAdd
    (h:=vectorOf squareLaw (xorColumn 2)) (g:=vectorOf squareLaw (xorColumn 3))
    ⟨_,realizedVector _ _⟩ ⟨_,realizedVector _ _⟩
  have v := coneAdd u p (by linarith : 0≤(1-t)/4) m
  apply Eq.mp _ v
  congr 1
  funext S
  rw [Pi.add_apply,xorValue]
  simp only [prism,byKind,lookup]
  split_ifs <;> ring

/-- A full-dimensional box of actual points of the section, all excluded
    from the entropy tables of single finite laws. -/
theorem missingBox {r g k : ℝ} (a : 32/125≤r) (b : r≤97/256)
    (c : 0≤g) (d : g≤gainA (1/256)/4) (h : 0≤k) (e : k≤1/32) :
    original (prism r g k) ∧ prism r g k ∉ finiteLaws := by
  let t := (1/2-r)*64/31
  have lo : 1/4≤t := by unfold t;linarith
  have hi : t≤1 := by unfold t;linarith
  have j : 0<t := by linarith
  have u : g/t≤gainA (1/256) :=
    (div_le_iff₀ j).mpr (by nlinarith [mul_le_mul_of_nonneg_left lo gainWidth.le])
  have v : k/t≤1/8 := (div_le_iff₀ j).mpr (by linarith)
  have w := realizedPrism (r:=1/64) le_rfl (by norm_num) (div_nonneg c j.le) u
    (div_nonneg h j.le) v
  have z := interpolateXor ⟨16384,w.2⟩ (div_nonneg c j.le) j.le hi
  rw [show (1-t)/2+t*(1/64)=r by unfold t;ring,mul_div_cancel₀ _ j.ne',
    mul_div_cancel₀ _ j.ne'] at z
  refine ⟨z,?_⟩
  rw [sameLaws]
  intro q
  have f := excludedBand ((sameBody _).mp z) q
  simp +decide [prism,coords] at f
  linarith

#print axioms interpolateXor
#print axioms missingBox
end Spectrum.Sheets

