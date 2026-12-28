import Taper

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

/-- Closed-form cases in order of precedence, then the grid parametrization. -/
def region (r g k : ℝ) : Prop :=
  if 32/125≤r then False
  else if r=0 then g=0 ∧ 0≤k ∧ k≤1/2
  else if r+2*g+k=1/2 ∧ g≠0 then False
  else if 0≤r ∧ r≤1/32 ∧ g≤gainA (limitP r) ∧ k≤reach r then 0≤g ∧ 0≤k
  else generated (prism r g k)

theorem chartRegion (r g k : ℝ) :
    (sectionBody (prism r g k) ∧ prism r g k∈entropic) ↔ region r g k := by
  unfold region
  split
  · next t =>
    refine iff_false_intro ?_
    rintro ⟨a,b⟩
    have v := excludedBand a b
    simp +decide [prism,coords] at v
    linarith
  split
  · next e =>
    subst r
    constructor
    · rintro ⟨a,_⟩
      obtain ⟨u,v,w,t⟩ := necessary a
      exact ⟨by linarith,u,by linarith⟩
    rintro ⟨rfl,p,q⟩
    have a : prism 0 0 k=coords (1/2+k) 1 ((1/2+k+1)/2) := by
      rw [prism];congr 1 <;> ring
    rw [a]
    have b := faceRealization (1/2+k) (by linarith) (by linarith)
    exact ⟨((fullTopSegment _).mpr ⟨⟨_,by linarith,by linarith,rfl⟩,b⟩).1,⟨64,b⟩⟩
  split
  · next t => exact iff_false_intro fun ⟨a,b⟩ => t.2 (edgeRule a b t.1)
  split
  · next t => exact taper t.1 t.2.1 t.2.2.1 t.2.2.2
  exact generateAll _

theorem pc5411_revised (h : Vector4) :
    (sectionBody h ∧ h∈entropic) ↔
    SectionEq h ∧ region (1-h {2,3}) ((3+2*h {2}-h {2,3}-4*h {0,2})/2)
      (2*h {0,2}-3/2) := by
  have e (t : SectionEq h) := (section_coords h t).trans (affineChart _ _ _)
  constructor
  · intro a
    have t := a.1.2.1
    exact ⟨t,(chartRegion _ _ _).mp (by rw [←e t];exact a)⟩
  rintro ⟨p,q⟩
  exact (e p).symm ▸ (chartRegion _ _ _).mpr q

#print axioms chartRegion
#print axioms pc5411_revised
end Spectrum
