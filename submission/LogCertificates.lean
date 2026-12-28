import MatchingLaw

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

theorem logLower (a b m n : ℕ) (pa : 0<a) (pb : 0<b) (pn : 0<n)
    (w : a^n * 2^m < b^n) :
    ((m:ℝ)/n)*Real.log 2 < -Real.log ((a:ℝ)/b) := by
  have t : (a:ℝ)^n * 2^m < (b:ℝ)^n := by exact_mod_cast w
  have j := Real.log_lt_log (by positivity) t
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at j
  rw [Real.log_div (by positivity) (by positivity),div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

theorem binaryNinth : (1:ℝ)/2*Real.log 2 < Real.binEntropy (1/9) := by
  have a : (19:ℝ)/6*Real.log 2 < -Real.log (1/9) := by
    exact_mod_cast logLower 1 9 19 6 (by decide) (by decide) (by decide) (by decide)
  have b : (1:ℝ)/6*Real.log 2 < -Real.log (8/9) := by
    exact_mod_cast logLower 8 9 1 6 (by decide) (by decide) (by decide) (by decide)
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,show (1:ℝ)-1/9=8/9 by norm_num]
  linarith

theorem logCap : (46:ℝ)/17*Real.log 2 < -Real.log (153/1000) := by
  exact_mod_cast logLower 153 1000 46 17 (by decide) (by decide) (by decide) (by decide)

theorem binaryCap : (77:ℝ)/125*Real.log 2 < Real.binEntropy (153/1000) := by
  have a : (11:ℝ)/46*Real.log 2 < -Real.log (847/1000) := by
    exact_mod_cast logLower 847 1000 11 46 (by decide) (by decide) (by decide) (by decide)
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,show (1:ℝ)-153/1000=847/1000 by norm_num]
  linarith [logCap,basePos]

theorem threeLower :
    (93:ℝ)/125*Real.log 2 <
      16561/20000 * (-Real.log (16561/20000)) +
      153/1000 * (-Real.log (153/1000)) + 379/20000 * (-Real.log (379/20000)) := by
  have a : (16:ℝ)/59*Real.log 2 < -Real.log (16561/20000) := by
    exact_mod_cast logLower 16561 20000 16 59 (by decide) (by decide) (by decide) (by decide)
  have b : (17:ℝ)/3*Real.log 2 < -Real.log (379/20000) := by
    exact_mod_cast logLower 379 20000 17 3 (by decide) (by decide) (by decide) (by decide)
  linarith [logCap,basePos]

#print axioms logLower
#print axioms binaryNinth
#print axioms logCap
#print axioms binaryCap
#print axioms threeLower
end Spectrum
