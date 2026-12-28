import IntervalData

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

set_option maxHeartbeats 1400000 in
theorem paddingFormula {v : Vector4} (t : tightTable v) (b : balanced v) (k : ℝ) :
    v + padding v k = strand v k := by
  obtain ⟨e,a,c,d,f,g,u⟩ := t
  have h := b.1
  unfold interaction at h
  funext S
  rcases allSubsets S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [padding,carry,strand,prism,surplus,lost,interaction,coords]
  all_goals linarith

theorem saturated {x y z : ℝ} (e : Ingleton (coords x y z)) :
    let v := coords x y z
    balanced v ∧ floorK v≤2*z-3/2 ∧ 2*z-3/2≤ceilK v ∧
      strand v (2*z-3/2) = v := by
  have i := coordIngleton.mp e
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp +decide [balanced,interaction,surplus,lost,coords];linarith
  · simp +decide [floorK,coords];constructor <;> linarith
  · simp +decide [ceilK,coords];linarith
  · rw [strand,prism]
    have r : lost (coords x y z)=1-y := by simp +decide [lost,coords];ring
    have m : surplus (coords x y z)=(1-y)/2-(2*z-1-x) := by
      rw [surplus,r];simp +decide [interaction,coords];ring
    rw [r,m]
    congr 1 <;> ring

def diagramUnion (h : Vector4) :=
  ∃ n : ℕ, ∃ D : Diagram n, proper D ∧ balanced (gridVector D) ∧
    ∃ k ∈ Set.Icc (floorK (gridVector D)) (ceilK (gridVector D)),
      h=strand (gridVector D) k

theorem sectionSegments (h : Vector4) :
    (sectionBody h ∧ h∈entropic) ↔ diagramUnion h := by
  constructor
  · rintro ⟨s,v⟩
    have e := section_coords h s.2.1
    have a := s.2.2
    rw [e] at v a
    obtain ⟨n,t⟩ := v
    obtain ⟨D,w,j⟩ := extractDiagram t
    obtain ⟨b,p,q,u⟩ := saturated a
    refine ⟨n,D,w,?_⟩
    rw [j]
    exact ⟨b,_,⟨p,q⟩,e.trans u.symm⟩
  rintro ⟨n,D,w,t,k,⟨p,q⟩,rfl⟩
  have a := entropicAdd (show gridVector D ∈ entropic from ⟨_,diagramRealized D⟩)
    (paddingEntropic p q)
  rw [paddingFormula (gridTight w) t] at a
  exact ⟨⟨subset_closure a,coordsSection _ _ _,coordIngleton.mpr (by linarith [t.2])⟩,a⟩

#print axioms paddingFormula
#print axioms saturated
#print axioms sectionSegments
end Spectrum
