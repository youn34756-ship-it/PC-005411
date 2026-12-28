import ColoredGrid

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def tightTable (v : Vector4) :=
  v ∅=0 ∧ v {0,1}=v {0}+v {1} ∧ v {0,1,2}=v {0}+v {1} ∧
  v {0,1,3}=v {0}+v {1} ∧ v {0,2,3}=v {0}+v {1} ∧
  v {1,2,3}=v {0}+v {1} ∧ v {0,1,2,3}=v {0}+v {1}

variable {n : ℕ}

theorem gridInputs (D : Diagram n) :
    bits (gridLaw D) id = gridVector D {0} + gridVector D {1} := by
  have f := productBits D.row D.col id (fun _ => ())
  have g := productBits D.row D.col (fun _ => ()) id
  rw [constantBits D.col _ (by intros;rfl),add_zero] at f
  rw [constantBits D.row _ (by intros;rfl),zero_add] at g
  rw [gridVector,vectorSingleton,vectorSingleton]
  apply Eq.trans (productBits D.row D.col id id)
  rw [←f,←g]
  apply congrArg₂ (·+·) <;> apply bitsSame <;> intro u v <;>
    simp +decide [labelGrid,productVar]

theorem gridRecovery {D : Diagram n} (a : proper D) (S : Finset Index)
    (v : (0∈S ∧ 1∈S) ∨ ((0∈S ∨ 1∈S) ∧ 2∈S ∧ 3∈S)) :
    gridVector D S=gridVector D {0}+gridVector D {1} := by
  rw [←gridInputs,gridVector]
  apply le_antisymm
  · exact (bitOrder _ (fun u w e => congrArg (tupleOf (labelGrid D) S) (show u=w from e))).1
  apply supportBits
  intro x y p q t
  have e := (tupleEq _ _ _ _).mp t
  rcases v with ⟨u,w⟩|⟨r,s,z⟩
  · exact Prod.ext (e 0 u) (e 1 w)
  exact a x y p q (Prod.ext (e 2 s) (e 3 z)) (r.imp (e 0) (e 1))

theorem gridTight {D : Diagram n} (a : proper D) : tightTable (gridVector D) :=
  ⟨emptyZero _ _,gridRecovery a _ (by decide),gridRecovery a _ (by decide),
    gridRecovery a _ (by decide),gridRecovery a _ (by decide),
    gridRecovery a _ (by decide),gridRecovery a _ (by decide)⟩

#print axioms gridInputs
#print axioms gridRecovery
#print axioms gridTight
end Spectrum
