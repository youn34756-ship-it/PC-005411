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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Finset
noncomputable section
namespace Spectrum


open Filter Topology

def part (s : ℕ) (t : ℝ) := t * ∑ i ∈ range s, (1-t)^(i+1)/((i:ℝ)+1)

theorem step (s i : ℕ) (hs : 0<s) (hi : s ≤ i) (t : ℝ) (ht : 0≤t) (hu : t≤1) :
    0 ≤ part (i+1) t - part i t ∧
    part (i+1) t - part i t ≤ ((1-t)^(i+1)-(1-t)^(i+2))/(s:ℝ) := by
  have a : (s:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show s ≤ i+1 by omega)
  have b : 0<(s:ℝ) := by exact_mod_cast hs
  have c : 0≤1-t := by linarith
  unfold part
  rw [sum_range_succ,mul_add,add_sub_cancel_left,← mul_div_assoc]
  constructor
  · positivity
  · rw [show (1-t)^(i+1)-(1-t)^(i+2) = t*(1-t)^(i+1) by rw [pow_succ (1-t) (i+1)];ring]
    exact div_le_div_of_nonneg_left (by positivity) b a

theorem telescope (s i : ℕ) (hs : 0<s) (hi : s ≤ i) (t : ℝ) (ht : 0≤t) (hu : t≤1) :
    part s t ≤ part i t ∧ part i t - part s t ≤ ((1-t)^(s+1)-(1-t)^(i+1))/(s:ℝ) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨a,b⟩ := step s i hs hi t ht hu
    constructor
    · linarith [ih.1]
    · have f := add_le_add ih.2 b
      rw [← add_div] at f
      convert f using 1 <;> ring

theorem uniform (s : ℕ) (hs : 0<s) (t : ℝ) (ht : 0≤t) (hu : t≤1) :
    |part s t - t*(-Real.log t)| ≤ 1/(s:ℝ) := by
  have ps : 0<(s:ℝ) := by exact_mod_cast hs
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [part]
  have c : 0≤1-t := by linarith
  have k := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |1-t|<1 by rw [abs_of_nonneg c]; linarith)
  rw [sub_sub_cancel] at k
  have u : Tendsto (fun i => part i t) atTop (𝓝 (t*(-Real.log t))) :=
    k.tendsto_sum_nat.const_mul t
  apply le_of_tendsto ((tendsto_const_nhds.sub u).abs)
  filter_upwards [eventually_ge_atTop s] with i hi
  obtain ⟨a,b⟩ := telescope s i hs hi t ht hu
  show |part s t - part i t| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a)]
  refine b.trans (div_le_div_of_nonneg_right ?_ ps.le)
  exact (sub_le_self _ (by positivity)).trans (pow_le_one₀ c (by linarith))

#print axioms step
#print axioms telescope
#print axioms uniform
end Spectrum
