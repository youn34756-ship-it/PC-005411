import BaseImports
noncomputable section
open Finset Filter Topology
namespace Spectrum

/-- Label each of the four variables on the same finite sample space.
Relabeling their ranges by atom numbers and padding by zeros costs nothing. -/
abbrev Index := Fin 4
abbrev Table (n : ℕ) := Fin n → Index → Fin n
abbrev Vector4 := Finset Index → ℝ
variable {n : ℕ}

def cells (X : Table n) (S : Finset Index) :=
  univ.image (fun a => fun i : S => X a i)
def mass (X : Table n) (S : Finset Index) (p : Fin n → ℝ) (y : S → Fin n) :=
  ∑ a ∈ univ.filter (fun a => (fun i : S => X a i) = y), p a
def natH (X : Table n) (S : Finset Index) (p : Fin n → ℝ) :=
  ∑ y ∈ cells X S, mass X S p y * (-Real.log (mass X S p y))
def RealizedAt (h : Vector4) (n : ℕ) : Prop :=
  ∃ (X : Table n) (p : Fin n → ℝ), (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
    ∀ S, natH X S p / Real.log 2 = h S

end Spectrum
