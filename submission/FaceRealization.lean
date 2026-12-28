import BitCarriers

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

theorem allSubsets (S : Finset Index) : S=∅ ∨
    S={0} ∨
    S={1} ∨
    S={0,1} ∨
    S={2} ∨
    S={0,2} ∨
    S={1,2} ∨
    S={0,1,2} ∨
    S={3} ∨
    S={0,3} ∨
    S={1,3} ∨
    S={0,1,3} ∨
    S={2,3} ∨
    S={0,2,3} ∨
    S={1,2,3} ∨
    S={0,1,2,3} := by
  revert S;decide

def faceBits (a b : ℝ) :=
  (carry {0,2,3} a + carry {1,2,3} a) +
    ((carry {0,2} b + carry {1,2} b) + (carry {0,3} b + carry {1,3} b))

set_option maxHeartbeats 1000000 in
theorem faceFormula (x : ℝ) :
    faceBits (x-1/2) ((1-x)/2) = coords x 1 ((x+1)/2) := by
  funext S
  rcases allSubsets S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [faceBits,Pi.add_apply,coords,carry]
  all_goals ring

theorem faceRealization (x : ℝ) (a : 1/2≤x) (b : x≤1) :
    RealizedAt (coords x 1 ((x+1)/2)) 64 := by
  have u (S) := carryBits S (by linarith : 0≤x-1/2) (by linarith)
  have v (S) := carryBits S (by linarith : 0≤(1-x)/2) (by linarith)
  rw [←faceFormula]
  exact combineRealizations (combineRealizations (u _) (u _))
    (combineRealizations (combineRealizations (v _) (v _)) (combineRealizations (v _) (v _)))

theorem entireTopFace {h : Vector4} (a : sectionBody h) (b : h {2,3}=1) :
    RealizedAt h 64 := by
  obtain ⟨x,p,q,rfl⟩ := topConstraint a b
  exact faceRealization x p q

#print axioms allSubsets
#print axioms faceFormula
#print axioms faceRealization
#print axioms entireTopFace
end Spectrum
