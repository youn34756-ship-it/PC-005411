import TwinShape

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {p : ℝ} (a : 0≤p) (b : p≤1)


def lossA (p : ℝ) := 4*p*(1-p)
def gainA (p : ℝ) :=
  coin (p*p)+coin (p*(2-p)) - (2*coin p-2*p*(1-p))
def lossP (p : ℝ) := 4*coin p - 2*coin (2*p*(1-p))

def block (u r g : ℝ) := shape u (u-r/2+g) (2*u-r) (3*u/2)

include a b

theorem andOrBlock : RealizedAt (block (2*coin p) (lossA p) (gainA p)) 16 := by
  have m : separates bothOn oneOn := by unfold separates; decide
  have v := twinShape a b m (andOrMixed a b) (andOrOther a b)
  obtain ⟨e,t,_⟩ := outputMass a b
  rw [andOrCost,binaryBits _ bothOn,binaryBits _ oneOn,e,t] at v
  have j := twinRealized (pairLaw a b) bothOn oneOn
  rw [v] at j
  convert j using 1
  unfold block gainA lossA coin
  congr 1 <;> ring

theorem parityMixed :
    bits (pairLaw a b) (joinVar Prod.fst parityBit) +
      bits (pairLaw a b) (joinVar Prod.fst fixedBit)=3*coin p ∧
    bits (pairLaw a b) (joinVar Prod.snd parityBit) +
      bits (pairLaw a b) (joinVar Prod.snd fixedBit)=3*coin p := by
  obtain ⟨u,v⟩ := projectionBits a b
  have t := squareBits a b
  constructor
  · rw [bitsSame (Y:=id) _ (by unfold joinVar;decide),
      bitsSame (X:=joinVar Prod.fst fixedBit) (Y:=Prod.fst) _ (by unfold joinVar;decide),u,t];ring
  · rw [bitsSame (Y:=id) _ (by unfold joinVar;decide),
      bitsSame (X:=joinVar Prod.snd fixedBit) (Y:=Prod.snd) _ (by unfold joinVar;decide),v,t];ring

theorem parityBlock : RealizedAt (block (2*coin p) (lossP p) 0) 16 := by
  have m : separates parityBit fixedBit := by unfold separates;decide
  have v := twinShape a b m (parityMixed a b).1 (parityMixed a b).2
  have u : bits (pairLaw a b) (joinVar parityBit fixedBit)=bits (pairLaw a b) parityBit :=
    bitsSame _ (by simp [joinVar,fixedBit])
  rw [u,constantBits _ fixedBit (by intros;rfl),binaryBits _ parityBit,(outputMass a b).2.2] at v
  have j := twinRealized (pairLaw a b) parityBit fixedBit
  rw [v] at j
  convert j using 1
  unfold block lossP coin
  congr 1 <;> ring

#print axioms andOrBlock
#print axioms parityMixed
#print axioms parityBlock
end Spectrum
