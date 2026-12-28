import Majorization

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C D : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem matchingExclusion (L : Law Ω) (I : Ω → A) (J : Ω → B) (K : Ω → C) (U : Ω → D)
    (m : Matching L I J (joinVar K U)) (p : bits L K≤77/125) (q : bits L U≤77/125) :
    93/125 < bits L (joinVar K U) := by
  obtain ⟨i,a⟩ := halfHeavy L I m.left
  obtain ⟨j,b⟩ := halfHeavy L J m.right
  rcases le_total ((1-wt L I i)+(1-wt L J j)) (19/100) with t|t
  · exact smallLight m a b t
  obtain ⟨c,z⟩ := centralExists m a b
  obtain ⟨u,v⟩ := centralRange m z a b t
  exact cappedTail L _ c u v (jointCap L K U c (by linarith) p q)

theorem coordExclusion {x y z : ℝ} (v : coords x y z ∈ entropic)
    (g : Ingleton (coords x y z)) : 93/125 < y := by
  by_contra! t
  obtain ⟨_,_,_,r,_⟩ := sectionBounds (subset_closure v)
  have k : x≤77/125 := by linarith [coordIngleton.mp g]
  obtain ⟨n,h⟩ := v
  obtain ⟨L,X,e⟩ := lawOfRealized h
  have a : bits L (fun w => X w 2)≤77/125 := by
    rw [←vectorSingleton,e];simpa +decide [coords] using k
  have b : bits L (fun w => X w 3)≤77/125 := by
    rw [←vectorSingleton,e];simpa +decide [coords] using k
  have j := matchingExclusion L _ _ _ _ (sectionMatching L X e) a b
  rw [←vectorPair,e] at j
  simp +decide [coords] at j
  linarith

theorem excludedBand {h : Vector4} (s : sectionBody h) (e : h∈entropic) :
    93/125 < h {2,3} := by
  have g := s.2.2
  rw [section_coords h s.2.1] at e g
  exact coordExclusion e g

#print axioms matchingExclusion
#print axioms coordExclusion
#print axioms excludedBand
end Spectrum
