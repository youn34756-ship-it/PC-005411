import Coded

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Finset
open scoped Classical
structure Pattern (n : ℕ) where
  rows : Finset (Fin n)
  cols : Finset (Fin n)
  color : Cell n → Cell n
  deriving Countable

variable {n : ℕ}
abbrev W (n : ℕ) := Vec (n+n)
abbrev Pair (n : ℕ) := Domain (n+n)
def row (P : Pattern n) (w : W n) (i : Fin n) :=
  if i∈P.rows then w (Fin.castAdd n i) else 0
def col (P : Pattern n) (w : W n) (i : Fin n) :=
  if i∈P.cols then w (Fin.natAdd n i) else 0
def area (P : Pattern n) (w : W n) (i : Cell n) := row P w i.1*col P w i.2
def live (P : Pattern n) (w : W n) :=
  (∀ i ∈ P.rows, 0<row P w i) ∧ (∀ i ∈ P.cols, 0<col P w i)
def active (P : Pattern n) := P.rows ×ˢ P.cols
def matching (P : Pattern n) :=
  ∀ u ∈ active P, ∀ v ∈ active P, P.color u=P.color v →
    (u.1=v.1 ∨ u.2=v.2) → u=v
def labels (P : Pattern n) (u : Cell n) (i : Index) : Fin n :=
  if i=0 then u.1 else if i=1 then u.2 else if i=2 then (P.color u).1 else (P.color u).2

def fiber (P : Pattern n) (S : Finset Index) (i : Cell n) :=
  univ.filter fun j => tupleOf (labels P) S j=tupleOf (labels P) S i

def raw (P : Pattern n) (w : W n) (S : Finset Index) :=
  ∑ i ∈ active P, area P w i * (0-Real.log (∑ j ∈ fiber P S i, area P w j))

def target (x : Space) := coords (x 0) (x 1) (x 2)

def sq (t : ℝ) := t*t
def err (P : Pattern n) (x : Space) (w : W n) :=
  sq ((∑ i, row P w i)-1) + sq ((∑ i, col P w i)-1) +
  ∑ S : Finset Index, sq (raw P w S - target x S * Real.log 2)

variable {P : Pattern n} {w : W n}

theorem margins (h : live P w) :
    (∀ i, 0≤row P w i) ∧ (∀ i, 0≤col P w i) := by
  constructor
  · intro i;by_cases e : i∈P.rows
    · exact (h.1 i e).le
    simp [row,e]
  intro i;by_cases e : i∈P.cols
  · exact (h.2 i e).le
  simp [col,e]

theorem areaLive (h : live P w) (i : Cell n) : 0<area P w i ↔ i∈active P := by
  simp only [active,mem_product]
  constructor
  · intro t
    exact ⟨by by_contra b;simp [area,row,b] at t,by by_contra b;simp [area,col,b] at t⟩
  exact fun b => mul_pos (h.1 i.1 b.1) (h.2 i.2 b.2)

theorem positiveBlock (h : live P w) (S : Finset Index) (i : Cell n) (m : i∈active P) :
    0<∑ j ∈ fiber P S i, area P w j := by
  obtain ⟨a,b⟩ := margins h
  exact ((areaLive h i).mpr m).trans_le
    (single_le_sum (fun j _ => mul_nonneg (a j.1) (b j.2))
      (show i∈fiber P S i by simp [fiber]))

#print axioms margins
#print axioms areaLive
#print axioms positiveBlock
end Spectrum.Sheets
