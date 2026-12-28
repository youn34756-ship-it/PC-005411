import CoordinateBody

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def sectionLine (t : ℝ) := coords ((1+t)/4) ((1+t)/2) (3/4)

theorem sectionLineMem {t : ℝ} (p : 0≤t) (q : t≤1) :
    sectionBody (sectionLine t) := by
  refine ⟨?_,coordsSection _ _ _,coordIngleton.mpr (by linarith)⟩
  have u := entropicAdd
    (h:=vectorOf squareLaw (xorColumn 2)) (g:=vectorOf squareLaw (xorColumn 3))
    ⟨_,realizedVector _ _⟩ ⟨_,realizedVector _ _⟩
  have v : coords (1/2) 1 (3/4)∈entropic := by
    rw [show (3:ℝ)/4=(1/2+1)/2 by norm_num]
    exact ⟨64,faceRealization _ le_rfl (by norm_num)⟩
  have e := coneAdd u v (by linarith : 0≤(1-t)/4) p
  apply Eq.mp _ e
  congr 1
  funext S
  rw [sectionLine,Pi.add_apply,xorValue]
  simp only [byKind,lookup]
  split_ifs <;> ring

theorem missingSegment {t : ℝ} (p : 0≤t) (q : t≤61/125) :
    sectionBody (sectionLine t) ∧ sectionLine t∉entropic := by
  have a := sectionLineMem p (by linarith)
  refine ⟨a,?_⟩
  intro v
  have e := excludedBand a v
  rw [sectionLine,show coords ((1+t)/4) ((1+t)/2) (3/4) {2,3}=(1+t)/2 by
    simp +decide [coords]] at e
  linarith

theorem fullTopSegment (h : Vector4) :
    (sectionBody h ∧ h {2,3}=1) ↔
      (∃ x : ℝ, 1/2≤x ∧ x≤1 ∧ h=coords x 1 ((x+1)/2)) ∧ RealizedAt h 64 := by
  constructor
  · exact fun ⟨a,b⟩ => ⟨topConstraint a b,entireTopFace a b⟩
  rintro ⟨⟨x,_,_,rfl⟩,v⟩
  exact ⟨⟨subset_closure (show _∈entropic from ⟨64,v⟩),coordsSection _ _ _,
    coordIngleton.mpr (by linarith)⟩,by simp +decide [coords]⟩

#print axioms sectionLineMem
#print axioms missingSegment
#print axioms fullTopSegment
end Spectrum
