import MissingVolume

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The section-specific alternatives and the unrestricted characterization
    in one statement. Neither equivalence asserts finite-time decidability. -/
theorem pc5411_result :
    (∀ h : Vector4, (original h ∧ h∈finiteLaws) ↔
      SectionEq h ∧ signOK (readout h) ∧ ∃ T : Ticket, pass T (readout h)) ∧
    catalogue.Countable ∧
    (∀ h : Vector4, (original h ∧ h∈finiteLaws) ↔
      SectionEq h ∧ readout h∈⋃₀ catalogue) ∧
    (∀ h : Vector4, original h → h∈finiteLaws → 93/125 < h {2,3}) ∧
    (∀ h : Vector4, (original h ∧ h {2,3}=1) ↔
      (∃ x : ℝ, 1/2≤x ∧ x≤1 ∧ h=coords x 1 ((x+1)/2)) ∧ RealizedAt h 64) ∧
    0<gainA (1/256) ∧
    (∀ r g k : ℝ, 1/64≤r → r≤1/32 → 0≤g → g≤gainA (1/256) → 0≤k → k≤1/8 →
      original (prism r g k) ∧ RealizedAt (prism r g k) 16384) ∧
    (∀ r g k : ℝ, 32/125≤r → r≤97/256 → 0≤g → g≤gainA (1/256)/4 → 0≤k → k≤1/32 →
      original (prism r g k) ∧ prism r g k∉finiteLaws) := by
  refine ⟨pc5411_pointwise,catalogueCountable,pc5411,?_,?_,gainWidth,?_,
    fun _ _ _ => missingBox⟩
  · intro h
    rw [sameBody,sameLaws]
    exact excludedBand
  · intro h
    rw [sameBody]
    exact fullTopSegment h
  intro r g k
  rw [sameBody]
  exact realizedPrism

#print axioms pc5411_result
end Spectrum.Sheets

