import Exact
noncomputable section
open Finset
namespace Spectrum

/-- The equalities needed from the cross-section. The indices 0,1,2,3
are i,j,k,l. The inequality defining the Ingleton half-space is unnecessary. -/
structure SectionEq (h : Vector4) : Prop where
  empty : h ∅ = 0
  total : h univ = 1
  triple : ∀ i, h (univ.erase i) = 1
  swapIJ : ∀ S, h (S.image (Equiv.swap 0 1)) = h S
  swapKL : ∀ S, h (S.image (Equiv.swap 2 3)) = h S
  ind : h {0} + h {1} - h {0,1} - h ∅ = 0
  cond : h {0,1,2} + h {0,1,3} - h univ - h {0,1} = 0

def coords (x y z : ℝ) (S : Finset Index) : ℝ :=
  if S = ∅ then 0 else if S = {0} ∨ S = {1} then 1/2
  else if S = {2} ∨ S = {3} then x else if S = {2,3} then y
  else if S = {0,2} ∨ S = {0,3} ∨ S = {1,2} ∨ S = {1,3} then z else 1

theorem section_coords (h : Vector4) (a : SectionEq h) :
    h = coords (h {2}) (h {2,3}) (h {0,2}) := by
  have t0 : h {1,2,3} = 1 := by
    rw [show ({1,2,3} : Finset Index) = univ.erase 0 by decide,a.triple]
  have t1 : h {0,2,3} = 1 := by
    rw [show ({0,2,3} : Finset Index) = univ.erase 1 by decide,a.triple]
  have t2 : h {0,1,3} = 1 := by
    rw [show ({0,1,3} : Finset Index) = univ.erase 2 by decide,a.triple]
  have t3 : h {0,1,2} = 1 := by
    rw [show ({0,1,2} : Finset Index) = univ.erase 3 by decide,a.triple]
  have u : h {0,1,2,3} = 1 := by rw [show ({0,1,2,3} : Finset Index) = univ by decide,a.total]
  have s2 : h {1} = h {0} := by
    have g := a.swapIJ {0}
    rw [show ({0} : Finset Index).image (Equiv.swap 0 1) = {1} by decide] at g
    exact g
  have s8 : h {3} = h {2} := by
    have g := a.swapKL {2}
    rw [show ({2} : Finset Index).image (Equiv.swap 2 3) = {3} by decide] at g
    exact g
  have s6 : h {1,2} = h {0,2} := by
    have g := a.swapIJ {0,2}
    rw [show ({0,2} : Finset Index).image (Equiv.swap 0 1) = {1,2} by decide] at g
    exact g
  have s9 : h {0,3} = h {0,2} := by
    have g := a.swapKL {0,2}
    rw [show ({0,2} : Finset Index).image (Equiv.swap 2 3) = {0,3} by decide] at g
    exact g
  have s10 : h {1,3} = h {0,3} := by
    have g := a.swapIJ {0,3}
    rw [show ({0,3} : Finset Index).image (Equiv.swap 0 1) = {1,3} by decide] at g
    exact g
  have pair : h {0,1} = 1 := by linarith [a.cond,a.total]
  have half : h {0} = 1/2 := by linarith [a.ind,a.empty]
  have cases16 : ∀ S : Finset Index,
    S = ∅ ∨
    S = {0} ∨
    S = {1} ∨
    S = {0,1} ∨
    S = {2} ∨
    S = {0,2} ∨
    S = {1,2} ∨
    S = {0,1,2} ∨
    S = {3} ∨
    S = {0,3} ∨
    S = {1,3} ∨
    S = {0,1,3} ∨
    S = {2,3} ∨
    S = {0,2,3} ∨
    S = {1,2,3} ∨
    S = {0,1,2,3} := by decide
  funext S
  rcases cases16 S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [coords,a.empty,t0,t1,t2,t3,u,s2,s8,s6,s9,s10,pair,half]

theorem pc5411_section (h : Vector4) (a : SectionEq h) :
    (∃ n, RealizedAt h n) ↔ ∃ n, ∃ X : Table n, ∀ m : ℕ, 0 < m →
      Level (coords (h {2}) (h {2,3}) (h {0,2})) X m := by
  conv => rhs; rw [← section_coords h a]
  exact pc5411 h
end Spectrum
#print axioms Spectrum.pc5411_section
