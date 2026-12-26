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
import Mathlib.Analysis.SpecificLimits.Normed
open Finset
noncomputable section
namespace Spectrum


open Filter Topology

def testPoly (m : ℕ) (P : ℕ → ℝ) :=
  ∀ s : ℕ, 1 ≤ s → 1 ≤ 2*(8:ℝ)^(2*m)*(s:ℝ)^(4*m)*P s

theorem reject (m : ℕ) (P : ℕ → ℝ) (B r : ℝ)
    (hr : 0 ≤ r) (hlt : r<1)
    (hP : ∀ᶠ s : ℕ in atTop, P s ≤ B*r^s) : ¬ testPoly m P := by
  intro ht
  have z := tendsto_pow_const_mul_const_pow_of_lt_one (4*m) hr hlt
  have u : Tendsto (fun s : ℕ => (2*(8:ℝ)^(2*m)*B)*((s:ℝ)^(4*m)*r^s))
      atTop (𝓝 0) := by
    simpa using z.const_mul (2*(8:ℝ)^(2*m)*B)
  obtain ⟨s,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hP.and (u.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
  have w := mul_le_mul_of_nonneg_left h₂
    (show 0≤2*(8:ℝ)^(2*m)*(s:ℝ)^(4*m) by positivity)
  exact h₃.not_ge (by linarith [ht s h₁])

theorem accept (m : ℕ) (P : ℕ → ℝ)
    (h : ∀ s : ℕ, 1≤s → (1/(8*(s:ℝ)^2))^(2*m)/2 ≤ P s) :
    testPoly m P := by
  intro s hs
  have a : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  calc
    (1:ℝ) = 2*(8:ℝ)^(2*m)*(s:ℝ)^(4*m)*((1/(8*(s:ℝ)^2))^(2*m)/2) := by
      rw [div_pow,one_pow,mul_pow,← pow_mul,show 2*(2*m)=4*m by omega]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h s hs) (by positivity)

/-- The gap and the constant may depend on the alphabet size. -/
theorem fixedSize (m : ℕ) (P : ℕ → ℝ) (E : Prop)
    (yes : E → ∀ s : ℕ, 1≤s → (1/(8*(s:ℝ)^2))^(2*m)/2 ≤ P s)
    (no : ¬ E → ∃ B r : ℝ, 0 ≤ r ∧ r<1 ∧ ∀ᶠ s : ℕ in atTop, P s ≤ B*r^s) :
    E ↔ testPoly m P := by
  refine ⟨fun h => accept m P (yes h),?_⟩
  intro ht
  by_contra e
  obtain ⟨B,r,hr,hl,hp⟩ := no e
  exact reject m P B r hr hl hp ht

theorem uniformGap (D D' ε : ℝ) (hd : ε ≤ D)
    (h : |D'-D|≤ε/2) : 1-D' ≤ 1-ε/2 := by
  rw [abs_le] at h
  linarith

#print axioms reject
#print axioms accept
#print axioms fixedSize
#print axioms uniformGap
end Spectrum
