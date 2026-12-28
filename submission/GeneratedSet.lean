import Rectification

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def generated (h : Vector4) :=
  ∃ n : ℕ, ∃ D : Diagram n, proper D ∧
    let v := gridVector D
    imbalance v≤1 ∧ 0≤benefit v ∧
    ∃ k ∈ Set.Icc (floorK (correct v)) (ceilK (correct v)),
      h=prism (lost v+imbalance v) (benefit v) k

theorem generateAll (h : Vector4) : (sectionBody h ∧ h∈entropic) ↔ generated h := by
  constructor
  · intro a
    obtain ⟨n,D,p,b,k,u,rfl⟩ := (sectionSegments h).mp a
    obtain ⟨e,f,g,t⟩ := correctId b
    refine ⟨n,D,p,t,by rw [g];exact b.2,k,?_,?_⟩
    · rwa [e]
    rw [f,g];rfl
  rintro ⟨n,D,p,a,b,k,⟨s,t⟩,rfl⟩
  obtain ⟨e,f,j⟩ := corrected a b
  obtain ⟨⟨u,v⟩,_⟩ := tuneSpec (show 0≤ imbalance (gridVector D) from abs_nonneg _) a
  have w : tune (imbalance (gridVector D))≤1 := by linarith
  have z : tightTable (correct (gridVector D)) := tightAdd (gridTight p) (barTight u w _)
  have r : correct (gridVector D)∈entropic := entropicAdd
    (show _∈entropic from ⟨_,diagramRealized D⟩) (barLaw u w _)
  have l := entropicAdd r (paddingEntropic s t)
  rw [paddingFormula z j,strand,e,f] at l
  exact ⟨⟨subset_closure l,coordsSection _ _ _,coordIngleton.mpr (by linarith)⟩,l⟩

theorem affineChart (x y z : ℝ) :
    coords x y z=prism (1-y) ((3+2*x-y-4*z)/2) (2*z-3/2) := by
  rw [prism];congr 1 <;> ring

theorem necessary {r g k : ℝ} (u : sectionBody (prism r g k)) :
    0≤k ∧ 0≤g ∧ 2*g≤r ∧ r+2*g+k≤1/2 := by
  obtain ⟨_,_,a,b,c⟩ := sectionBounds u.1
  have j := coordIngleton.mp u.2.2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem edgeRule {r g k : ℝ} (a : sectionBody (prism r g k))
    (b : prism r g k∈entropic) (e : r+2*g+k=1/2) : g=0 := by
  unfold prism at a b
  have q := edgeEquality b a.2.2 (by linarith)
  linarith

#print axioms generateAll
#print axioms affineChart
#print axioms necessary
#print axioms edgeRule
end Spectrum
