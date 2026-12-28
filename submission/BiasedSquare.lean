import MissingSegment

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {p : ℝ} (a : 0≤p) (b : p≤1)


def bern (a : 0≤p) (b : p≤1) : Law Bool :=
  ⟨fun w => if w then p else 1-p,
    fun w => by split;exact a;exact sub_nonneg.mpr b,by rw [Fintype.sum_bool];simp⟩

def pairLaw (a : 0≤p) (b : p≤1) := productLaw (bern a b) (bern a b)
def coin (p : ℝ) := Real.binEntropy p / Real.log 2

def bothOn (w : Square) := w.1 && w.2
def oneOn (w : Square) := w.1 || w.2
def parityBit (w : Square) := w.1 ^^ w.2
def fixedBit (_ : Square) := false

theorem coinBits : bits (bern a b) id=coin p := by
  rw [binaryBits,show wt (bern a b) id true=p by simp [wt,bern,sum_filter]]
  rfl

theorem projectionBits :
    bits (pairLaw a b) Prod.fst=coin p ∧ bits (pairLaw a b) Prod.snd=coin p := by
  constructor <;> rw [binaryBits] <;> unfold coin <;>
    congr 2 <;> simp [wt,sum_filter,Fintype.sum_prod_type,pairLaw,productLaw,bern] <;> ring

theorem squareBits : bits (pairLaw a b) id=2*coin p := by
  have v := productBits (bern a b) (bern a b) id id
  rw [coinBits,←two_mul] at v
  exact v

theorem outputMass :
    wt (pairLaw a b) bothOn true=p*p ∧
    wt (pairLaw a b) oneOn true=p*(2-p) ∧
    wt (pairLaw a b) parityBit true=2*p*(1-p) := by
  simp [wt,sum_filter,Fintype.sum_prod_type,pairLaw,productLaw,bern,
    bothOn,oneOn,parityBit]
  constructor <;> ring

theorem jointCost (X : Square → Bool) (Y : Square → Bool) :
    bits (pairLaw a b) (joinVar X Y) =
      (∑ w, atom (wt (pairLaw a b) (joinVar X Y) w)) / Real.log 2 := by
  rw [bits,hnat,←wtPush (pairLaw a b) (joinVar X Y)
    (fun w => -Real.log (wt (pairLaw a b) (joinVar X Y) w))]
  rfl

#print axioms coinBits
#print axioms projectionBits
#print axioms squareBits
#print axioms outputMass
#print axioms jointCost
end Spectrum
