import TwinDiagrams

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {p : ℝ} (a : 0≤p) (b : p≤1)


set_option maxHeartbeats 800000 in
theorem twinShape {F G : Square → Bool} (m : separates F G)
    (e : bits (pairLaw a b) (joinVar Prod.fst F) +
      bits (pairLaw a b) (joinVar Prod.fst G) = 3*coin p)
    (t : bits (pairLaw a b) (joinVar Prod.snd F) +
      bits (pairLaw a b) (joinVar Prod.snd G) = 3*coin p) :
    twin (pairLaw a b) F G = shape (2*coin p)
      (bits (pairLaw a b) F + bits (pairLaw a b) G)
      (2*bits (pairLaw a b) (joinVar F G)) (3*coin p) := by
  let L := pairLaw a b
  have v : separates G F := fun u w h j => m u w j h
  obtain ⟨i,j⟩ := projectionBits a b
  obtain ⟨c1,c2,c3,c4⟩ := jointInput L F G
  obtain ⟨r1,r2,r3,r4⟩ := jointInput L G F
  obtain ⟨d1,d2⟩ := jointOutput L m
  obtain ⟨w1,w2⟩ := jointOutput L v
  have z := squareBits a b
  have u := pairExchange L F G
  unfold L at *
  funext S
  rw [twin,Pi.add_apply,shape]
  rcases allSubsets S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide only [ite_true,ite_false]
  all_goals first
    | rw [emptyZero,emptyZero];ring
    | rw [vectorSingleton,vectorSingleton]
    | rw [c1,r1,z];ring
    | rw [c2,r2,z];ring
    | rw [c3,r3,z];ring
    | rw [c4,r4,z];ring
    | rw [d1,w1,z];ring
    | rw [d2,w2,z];ring
    | rw [vectorPair,vectorPair]
  all_goals simp +decide [col]
  all_goals first | exact e | exact t | exact (add_comm _ _).trans e | exact (add_comm _ _).trans t | ring1 | linarith

#print axioms twinShape
end Spectrum
