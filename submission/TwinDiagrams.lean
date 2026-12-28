import BooleanCosts

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def shape (t x y z : ℝ) : Vector4 := fun S =>
  let k := kind S
  if k=0 then 0 else if k=1 then t else if k=2 then x else
    if k=3 then y else if k=4 then z else 2*t

def col (F G : Square → Bool) (w : Square) (i : Index) :=
  if i=0 then w.1 else if i=1 then w.2 else if i=2 then F w else G w

def separates (F G : Square → Bool) :=
  ∀ u v, F u=F v → G u=G v → (u.1=v.1 ∨ u.2=v.2) → u=v

def twin (L : Law Square) (F G : Square → Bool) :=
  vectorOf L (col F G) + vectorOf L (col G F)

theorem twinRealized (L : Law Square) (F G : Square → Bool) :
    RealizedAt (twin L F G) 16 := by
  have t (X : Square → Index → Bool) : RealizedAt (vectorOf L X) 4 := by
    simpa only [Square,Fintype.card_prod,Fintype.card_bool] using realizedVector L X
  exact combineRealizations (t _) (t _)

theorem pairExchange (L : Law Square) (F G : Square → Bool) :
    bits L (joinVar G F)=bits L (joinVar F G) :=
  bitsSame L (by simp [joinVar,and_comm])

theorem jointInput (L : Law Square) (F G : Square → Bool) :
    vectorOf L (col F G) {0,1}=bits L id ∧
    vectorOf L (col F G) {0,1,2}=bits L id ∧
    vectorOf L (col F G) {0,1,3}=bits L id ∧
    vectorOf L (col F G) {0,1,2,3}=bits L id := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply bitsSame
    intro u v
    rw [tupleEq]
    constructor
    · intro h
      exact Prod.ext (h 0 (by decide)) (h 1 (by decide))
    · intro h;rw [show u=v from h];simp

theorem jointOutput {F G : Square → Bool} (L : Law Square) (h : separates F G) :
    vectorOf L (col F G) {0,2,3}=bits L id ∧
    vectorOf L (col F G) {1,2,3}=bits L id := by
  constructor
  all_goals
    apply bitsSame
    intro u v
    rw [tupleEq]
    constructor
    · intro r
      apply h u v (r 2 (by decide)) (r 3 (by decide))
      first | exact Or.inl (r 0 (by decide)) | exact Or.inr (r 1 (by decide))
    · intro t;rw [show u=v from t];simp

#print axioms twinRealized
#print axioms pairExchange
#print axioms jointInput
#print axioms jointOutput
end Spectrum
