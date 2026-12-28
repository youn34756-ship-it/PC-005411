import Realization

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {h : Vector4} {x y z : ℝ}

theorem closureOrder {f g : Vector4 → ℝ} (a : Continuous f) (b : Continuous g)
    (t : ∀ n, ∀ L : Law (Fin n), ∀ X : Table n, f (vectorOf L X)≤g (vectorOf L X))
    (e : h∈closure entropic) : f h≤g h := by
  apply closure_minimal _ (isClosed_le a b) e
  rintro w ⟨n,v⟩
  obtain ⟨L,X,rfl⟩ := lawOfRealized v
  exact t n L X

theorem conditionalBound (e : h∈closure entropic) (i j k : Index) :
    h {i,j,k} + h {k} ≤ h {i,k} + h {j,k} := by
  apply closureOrder ((continuous_apply _).add (continuous_apply _))
    ((continuous_apply _).add (continuous_apply _)) _ e
  intro n L X
  simp only [Pi.add_apply]
  rw [vectorTriple,vectorSingleton,vectorPair,vectorPair]
  exact conditional L _ _ _

theorem pairBounds (e : h∈closure entropic) (i j : Index) :
    h {i} ≤ h {i,j} ∧ h {i,j} ≤ h {i}+h {j} := by
  constructor
  · apply closureOrder (continuous_apply _) (continuous_apply _) _ e
    intro n L X
    rw [vectorSingleton,vectorPair]
    exact (bitOrder (X:=joinVar (fun w => X w i) (fun w => X w j)) (Y:=fun w => X w i) L (fun _ _ eq => congrArg Prod.fst eq)).1
  · apply closureOrder (continuous_apply _) ((continuous_apply _).add (continuous_apply _)) _ e
    intro n L X
    simp only [Pi.add_apply]
    rw [vectorPair,vectorSingleton,vectorSingleton]
    exact (independentBound L _ _).1

theorem coordIngleton : Ingleton (coords x y z) ↔ 4*z-3-2*x+y≤0 := by
  simp +decide [Ingleton,coords]
  constructor <;> intro h <;> linarith

theorem sectionBounds (e : coords x y z∈closure entropic) :
    x≤y ∧ y≤2*x ∧ 0≤2*z-1-x ∧ 1-y≤z-x ∧ 3/4≤z := by
  obtain ⟨a,b⟩ := pairBounds e 2 3
  have t := conditionalBound e 0 1 2
  have u := conditionalBound e 0 3 2
  have v := conditionalBound e 2 3 0
  simp +decide [coords] at a b t u v
  exact ⟨a,by linarith,by linarith,by linarith,by linarith⟩

theorem topConstraint (s : sectionBody h) (t : h {2,3}=1) :
    ∃ x : ℝ, 1/2≤x ∧ x≤1 ∧ h=coords x 1 ((x+1)/2) := by
  have e := section_coords h s.2.1
  rw [t] at e
  have v := s.1
  have w := s.2.2
  rw [e] at v w
  obtain ⟨a,b,c,_⟩ := sectionBounds v
  obtain ⟨j,k,l⟩ := face _ _ (coordIngleton.mp w) c b a
  exact ⟨_,k,l,e.trans (by rw [j])⟩

#print axioms closureOrder
#print axioms conditionalBound
#print axioms pairBounds
#print axioms coordIngleton
#print axioms sectionBounds
#print axioms topConstraint
end Spectrum
