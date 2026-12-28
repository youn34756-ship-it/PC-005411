import CommonStatistic

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A : Type} [Fintype Ω] [Fintype A]

theorem compressedBound (L : Law Ω) (X Y K U : Ω → A)
    (a : determines L K (posterior L X (joinVar K U)) ∧
      determines L U (posterior L X (joinVar K U)))
    (b : determines L K (posterior L Y (joinVar K U)) ∧
      determines L U (posterior L Y (joinVar K U))) :
    bits L (joinVar X Y)+3*bits L (joinVar K U) ≤
      bits L (joinVar X (joinVar K U)) + bits L (joinVar Y (joinVar K U)) +
      bits L K + bits L U := by
  let P := joinVar (posterior L X (joinVar K U)) (posterior L Y (joinVar K U))
  let W : Ω → Set.range P := Set.rangeFactorization P
  have d : determines L K W := fun u v p q e =>
    Subtype.ext (Prod.ext (a.1 u v p q e) (b.1 u v p q e))
  have e : determines L U W := fun u v p q j =>
    Subtype.ext (Prod.ext (a.2 u v p q j) (b.2 u v p q j))
  apply betweenBounds L X Y K U W d e
  · apply statisticBound _ _ _ _ (fun c => c.val.1) (fun _ => rfl)
    rintro ⟨_,w,rfl⟩ i
    exact div_nonneg (wtNonneg L (joinVar X (joinVar K U)) _) (wtNonneg L (joinVar K U) _)
  · apply statisticBound _ _ _ _ (fun c => c.val.2) (fun _ => rfl)
    rintro ⟨_,w,rfl⟩ i
    exact div_nonneg (wtNonneg L (joinVar Y (joinVar K U)) _) (wtNonneg L (joinVar K U) _)

theorem edgeEquality {x y z : ℝ} (a : coords x y z ∈ entropic)
    (b : Ingleton (coords x y z)) (e : 1-y=z-x) : 4*z-3-2*x+y=0 := by
  obtain ⟨n,t⟩ := a
  obtain ⟨L,T,h⟩ := lawOfRealized t
  have j := compressedBound L (fun w => T w 0) (fun w => T w 1) (fun w => T w 2)
    (fun w => T w 3)
  have u (i : Index) := doubleMarkov L (fun w => T w i)
    (fun w => T w 2) (fun w => T w 3)
  simp only [←vectorPair,←vectorTriple,←vectorSingleton,h] at j u
  have m := u 0
  have r := u 1
  simp +decide [coords] at j m r
  specialize m (by linarith)
  specialize r (by linarith)
  have t := j m.1 m.2 r.1 r.2
  linarith [coordIngleton.mp b]

#print axioms compressedBound
#print axioms edgeEquality
end Spectrum
