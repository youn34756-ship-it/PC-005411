import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace Spectrum


def loss (M : ℝ) (d : Fin 9 → ℝ) : ℝ := (∑ i, (d i)^2) / (144*M^2)

theorem loss_nonneg (M : ℝ) (d : Fin 9 → ℝ) : 0 ≤ loss M d := by
  unfold loss
  positivity

theorem loss_upper (M u : ℝ) (hm : 0<M) (d : Fin 9 → ℝ)
    (hd : ∀ i, |d i| ≤ M*u) : loss M d ≤ u^2 / 16 := by
  have h : (∑ i, (d i)^2) ≤ ∑ _i : Fin 9, (M*u)^2 := by
    apply sum_le_sum
    intro i _
    simpa using pow_le_pow_left₀ (abs_nonneg (d i)) (hd i) 2
  simp at h
  unfold loss
  apply (div_le_iff₀ (by positivity : 0<144*M^2)).mpr
  linarith

theorem visible (M : ℝ) (hm : 0<M) (d : Fin 9 → ℝ) (i : Fin 9) :
    (d i)^2 ≤ 144*M^2*loss M d := by
  unfold loss
  have h : (d i)^2 ≤ ∑ j, (d j)^2 :=
    single_le_sum (f:=fun j => (d j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [mul_div_cancel₀ _ (by positivity : 144*M^2≠0)]
  exact h

theorem bernoulli (x : ℝ) (n : ℕ) :
    1-(n:ℝ)*x ≤ (1-x)^n ∨ 1<x := by
  by_cases h : 1<x
  · exact Or.inr h
  left
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have b := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1-x)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg x)]

theorem local_mass (s : ℕ) (hs : 1≤s) (x : ℝ) (hx : 0≤x)
    (h : x ≤ (2/(s:ℝ))^2/16) : 1/2 ≤ (1-x)^s := by
  have a : (1:ℝ)≤s := by exact_mod_cast hs
  have b : 0<(s:ℝ) := by linarith
  have c : (s:ℝ)*x ≤ 1/4 := by
    have k := mul_le_mul_of_nonneg_left h b.le
    calc
      _ ≤ (s:ℝ)*((2/(s:ℝ))^2/16) := k
      _ ≤ 1/4 := by field_simp; linarith
  have d : x≤1/4 := by nlinarith
  rcases bernoulli x s with g | g <;> linarith

theorem polynomial_gap (m s : ℕ) (gap K : ℝ) (hk : 0≤K)
    (h : K ≤ 1-gap) (small : (1-gap)^s < (1/(8*(s:ℝ)^2))^(2*m)/2) :
    K^s < (1/(8*(s:ℝ)^2))^(2*m)/2 := by
  exact lt_of_le_of_lt (pow_le_pow_left₀ hk h s) small

theorem close_error (s M a b c d : ℝ) (hs : 1≤s) (hm : 1≤M)
    (h₁ : |a-b|≤8*s*(1/(8*s^2))) (h₂ : |b-c|≤(M-1)/s) (h₃ : |c-d|≤1/s) :
    |a-d|≤ M*(2/s) := by
  have h : 0<s := by linarith
  have g : 8*s*(1/(8*s^2))=1/s := by field_simp
  rw [g] at h₁
  have k : 1/s+(M-1)/s+1/s ≤ M*(2/s) := by field_simp; linarith
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

#print axioms loss_nonneg
#print axioms loss_upper
#print axioms visible
#print axioms bernoulli
#print axioms local_mass
#print axioms polynomial_gap
#print axioms close_error
end Spectrum
