import BalanceRoot

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {p : ℝ} (a : 0≤p) (b : p≤1)

include a b

theorem oneTight {F G : Square → Bool} (m : separates F G) :
    tightTable (vectorOf (pairLaw a b) (col F G)) := by
  obtain ⟨i,j⟩ := projectionBits a b
  obtain ⟨c,d,e,f⟩ := jointInput (pairLaw a b) F G
  obtain ⟨u,v⟩ := jointOutput (pairLaw a b) m
  rw [tightTable,vectorSingleton,vectorSingleton]
  change _ ∧ _ = bits _ Prod.fst + bits _ Prod.snd ∧ _
  have r : bits (pairLaw a b) id=bits (pairLaw a b) (fun w => col F G w 0) +
      bits (pairLaw a b) (fun w => col F G w 1) := by
    simp +decide [col,i,j,squareBits];ring
  exact ⟨emptyZero _ _,c.trans r,d.trans r,e.trans r,u.trans r,v.trans r,f.trans r⟩

theorem barTight (k : Index) : tightTable (bar p k) := by
  rw [bar,dite_eq_left ⟨a,b⟩]
  apply oneTight
  by_cases t : k=2
  · rw [ite_eq_left t,ite_eq_left t];unfold separates;decide
  rw [ite_eq_right t,ite_eq_right t];unfold separates;decide

theorem barMetrics (k : Index) :
    lost (bar p k)=lossP p/2 ∧
    interaction (bar p k) 2=(if k=2 then lossP p/2 else 0) ∧
    interaction (bar p k) 3=(if k=2 then 0 else lossP p/2) := by
  let L := pairLaw a b
  have i := (projectionBits a b).1
  have j := (projectionBits a b).2
  have t : bits L parityBit = coin (2*p*(1-p)) := by
    rw [binaryBits,(outputMass a b).2.2];rfl
  have m : bits L (joinVar Prod.fst parityBit)=2*coin p :=
    (bitsSame L (Y:=id) (by unfold joinVar;decide)).trans (squareBits a b)
  have n : bits L (joinVar Prod.snd parityBit)=2*coin p :=
    (bitsSame L (Y:=id) (by unfold joinVar;decide)).trans (squareBits a b)
  have x (F : Square → Bool) : bits L (joinVar F fixedBit)=bits L F :=
    bitsSame _ (by simp [joinVar,fixedBit])
  have y : bits L (joinVar fixedBit parityBit)=bits L parityBit :=
    bitsSame _ (by simp [joinVar,fixedBit])
  have z := constantBits L fixedBit (by intros;rfl)
  unfold L at *
  rw [bar,dite_eq_left ⟨a,b⟩]
  by_cases h : k=2
  all_goals simp +decide [h,lost,interaction,vectorPair,vectorSingleton,col,x,y,z,m,n,t,i,j,lossP]
  all_goals constructor <;> ring

#print axioms oneTight
#print axioms barTight
#print axioms barMetrics
end Spectrum
