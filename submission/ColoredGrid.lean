import DiagramPush

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

abbrev Cell (n : ℕ) := Fin n × Fin n

structure Diagram (n : ℕ) where
  row : Law (Fin n)
  col : Law (Fin n)
  colors : Cell n → Cell n

variable {n : ℕ}

def gridLaw (D : Diagram n) := productLaw D.row D.col

def labelGrid (D : Diagram n) (u : Cell n) (i : Index) : Fin n :=
  if i=0 then u.1 else if i=1 then u.2 else if i=2 then (D.colors u).1 else (D.colors u).2

def gridVector (D : Diagram n) := vectorOf (gridLaw D) (labelGrid D)

def proper (D : Diagram n) :=
  ∀ u v, 0<(gridLaw D).p u → 0<(gridLaw D).p v → D.colors u = D.colors v →
    (u.1=v.1 ∨ u.2=v.2) → u=v

theorem diagramRealized (D : Diagram n) : RealizedAt (gridVector D) (n*n) := by
  have : Nonempty (Cell n) := by
    by_contra! h
    have j := (gridLaw D).total
    change (∑ w : Cell n, (gridLaw D).p w)=1 at j
    simp at j
  simpa only [gridVector,Cell,Fintype.card_prod,Fintype.card_fin] using
    realizedVector (gridLaw D) (labelGrid D)

theorem matchImage {L : Law (Fin n)} {I J : Fin n → Fin n} {Y : Fin n → Cell n}
    (m : Matching L I J Y) :
    ∃ D : Diagram n, proper D ∧
      gridLaw D=push L (joinVar I J) ∧
      ∀ w, 0<L.p w → D.colors (I w,J w)=Y w := by
  have : Nonempty (Fin n) := by
    by_contra! h
    have j := L.total;simp at j
  let R := push L (joinVar I J)
  have a (z : Cell n) : ∃ w, 0<R.p z → 0<L.p w ∧ joinVar I J w=z := by
    by_cases e : 0<R.p z
    · obtain ⟨w,p,q⟩ := wtExists L (joinVar I J) e
      exact ⟨w,fun _ => ⟨p,q⟩⟩
    exact ⟨Classical.arbitrary _,fun t => (e t).elim⟩
  choose w s using a
  let D : Diagram n := ⟨push L I,push L J,fun z => Y (w z)⟩
  have v : gridLaw D=R := (pushIndependent m).symm
  refine ⟨D,?_,v,?_⟩
  · intro u t p q e f
    rw [v] at p q
    obtain ⟨i,x⟩ := s u p
    obtain ⟨j,y⟩ := s t q
    rw [←x,←y] at f ⊢
    change Y (w u)=Y (w t) at e
    rcases f with r|r
    · exact Prod.ext r (m.recR _ _ i j (Prod.ext r e))
    exact Prod.ext (m.recL _ _ i j (Prod.ext r e)) r
  intro u p
  obtain ⟨a,b⟩ := s (I u,J u) (p.trans_le (wtSelf L (joinVar I J) u))
  exact m.fn _ _ a p b

theorem extractDiagram {x y z : ℝ} (t : RealizedAt (coords x y z) n) :
    ∃ D : Diagram n, proper D ∧ gridVector D=coords x y z := by
  obtain ⟨L,X,e⟩ := lawOfRealized t
  obtain ⟨D,p,q,r⟩ := matchImage (sectionMatching L X e)
  refine ⟨D,p,?_⟩
  rw [gridVector,q,←e]
  apply pushVector
  intro w j i
  have a := r w j
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i;decide
  rcases b with rfl|rfl|rfl|rfl <;> simp +decide [labelGrid,joinVar,a]

#print axioms diagramRealized
#print axioms matchImage
#print axioms extractDiagram
end Spectrum
