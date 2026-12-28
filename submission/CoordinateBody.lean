import XorPlane

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def kind (S : Finset Index) : ℕ :=
  if S = ∅ then 0 else if S = {0} ∨ S = {1} then 1
  else if S = {2} ∨ S = {3} then 2 else if S = {2,3} then 3
  else if S = {0,2} ∨ S = {0,3} ∨ S = {1,2} ∨ S = {1,3} then 4 else 5

def lookup (x y z : ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else if k=1 then 1/2 else if k=2 then x else if k=3 then y else if k=4 then z else 1

theorem byKind (x y z : ℝ) (S : Finset Index) :
    coords x y z S = lookup x y z (kind S) := by
  unfold coords kind
  split_ifs <;> norm_num [lookup]

theorem coordsSection (x y z : ℝ) : SectionEq (coords x y z) := by
  have a : ∀ S : Finset Index, kind (S.image (Equiv.swap 0 1))=kind S := by decide
  have b : ∀ S : Finset Index, kind (S.image (Equiv.swap 2 3))=kind S := by decide
  have t : ∀ i : Index, kind (univ.erase i)=5 := by decide
  constructor
  · simp +decide [coords]
  · simp +decide [coords]
  · intro i;rw [byKind,t];norm_num [lookup]
  · intro S;rw [byKind,byKind,a]
  · intro S;rw [byKind,byKind,b]
  · simp +decide [coords];norm_num
  · simp +decide [coords]

theorem xorValue (S : Finset Index) :
    vectorOf squareLaw (xorColumn 2) S + vectorOf squareLaw (xorColumn 3) S =
      4*coords (1/4) (1/2) (3/4) S := by
  let val := fun k : ℕ => if k=0 then 0 else if k=1 then 2 else
    if k=2 then 1 else if k=3 then 2 else if k=4 then 3 else 4
  have e : ∀ S : Finset Index, rankXor 2 S+rankXor 3 S=val (kind S) := by
    unfold val;decide
  rw [xorRank 2 (Or.inl rfl),xorRank 3 (Or.inr rfl),←Nat.cast_add,e,byKind]
  unfold lookup val
  split_ifs <;> norm_num

#print axioms byKind
#print axioms coordsSection
#print axioms xorValue
end Spectrum
