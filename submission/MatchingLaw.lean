import SupportedFibers

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


structure Matching (L : Law Ω) (I : Ω → A) (J : Ω → B) (Y : Ω → C) : Prop where
  left : bits L I=1/2
  right : bits L J=1/2
  full : bits L (joinVar I J)=1
  indep : ∀ i j, wt L (joinVar I J) (i,j)=wt L I i * wt L J j
  recL : determines L (joinVar J Y) I
  recR : determines L (joinVar I Y) J
  fn : determines L (joinVar I J) Y

theorem matchSwap {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
    (m : Matching L I J Y) : Matching L J I Y := by
  have e : ∀ u v, joinVar J I u=joinVar J I v ↔ joinVar I J u=joinVar I J v := by
    simp [joinVar,and_comm]
  refine ⟨m.right,m.left,(bitsSame L e).trans m.full,?_,m.recR,m.recL,?_⟩
  · intro j i
    rw [mul_comm,←m.indep]
    unfold wt
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp [joinVar,and_comm]
  exact fun u v p q t => m.fn u v p q ((e u v).mp t)

theorem sectionMatching [Fintype A] (L : Law Ω) (X : Ω → Index → A)
    {x y z : ℝ} (h : vectorOf L X=coords x y z) :
    Matching L (fun w => X w 0) (fun w => X w 1)
      (joinVar (fun w => X w 2) (fun w => X w 3)) := by
  let I := fun w => X w 0
  let J := fun w => X w 1
  let Y := joinVar (fun w => X w 2) (fun w => X w 3)
  have a : bits L I=1/2 := by rw [show bits L I=_ from (vectorSingleton L X 0).symm,h];simp +decide [coords]
  have b : bits L J=1/2 := by rw [show bits L J=_ from (vectorSingleton L X 1).symm,h];simp +decide [coords]
  have c : bits L (joinVar I J)=1 := by rw [←vectorPair,h];simp +decide [coords]
  have d : bits L (joinVar I Y)=1 := by rw [←vectorTriple,h];simp +decide [coords]
  have e : bits L (joinVar J Y)=1 := by rw [←vectorTriple,h];simp +decide [coords]
  have t : bits L (joinVar I (joinVar J Y))=1 := by
    have g : bits L (joinVar I (joinVar J Y))=vectorOf L X {0,1,2,3} := by
      apply bitsSame
      intro u v
      simp [tupleEq,I,J,Y,joinVar]
    rw [g,h];simp +decide [coords]
  refine ⟨a,b,c,(independentBound L I J).2 (by linarith),inputRecover L (e.trans t.symm),?_,?_⟩
  · apply inputRecover
    rw [d,←t]
    apply bitsSame
    intro u v
    simp [joinVar,and_left_comm,I,J,Y]
  · have v := noExtra (X:=joinVar I (joinVar J Y)) (Y:=joinVar I J) L
      (fun u v j => by simp only [joinVar,Prod.mk.injEq] at j ⊢; exact ⟨j.1,j.2.1⟩)
      (c.trans t.symm)
    intro u w p q r
    exact congrArg (fun z : A × A × A × A => z.2.2) (v u w p q r)

#print axioms matchSwap
#print axioms sectionMatching
end Spectrum
