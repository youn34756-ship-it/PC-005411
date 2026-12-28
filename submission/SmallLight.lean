import CodeInequality

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}


theorem feeBound : fee < 1/55 * Real.log 2 := by
  have u : (81:ℝ)^55 < 80^55 * 2 := by norm_num
  have v := Real.log_lt_log (by positivity) u
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow,Real.log_pow] at v
  rw [fee,Real.log_div (by norm_num) (by norm_num)]
  norm_num at v
  linarith

theorem logEighty : Real.log 80 ≤ 13/2 * Real.log 2 := by
  have u : (80:ℝ)^2 < 2^13 := by norm_num
  have v := Real.log_lt_log (by positivity) u
  rw [Real.log_pow,Real.log_pow] at v
  norm_num at v
  linarith

theorem smallBudget {a d : ℝ} (p : 0≤a) (q : a≤1/9) (u : 0≤d) (v : d≤1/9)
    (e : a+d≤19/100) :
    expectedBill a d (1/2*Real.log 2) + expectedBill d a (1/2*Real.log 2) <
      2*(1-93/125)*Real.log 2 := by
  unfold expectedBill
  linarith only [feeBound,basePos,mul_le_mul_of_nonneg_right e basePos.le,
    mul_le_mul_of_nonneg_left logEighty (mul_nonneg p u),
    mul_le_mul_of_nonneg_left (binaryChord p q) u,
    mul_le_mul_of_nonneg_left (binaryChord u v) p]

theorem smallLight (m : Matching L I J Y) {i : A} {j : B} (a : Heavy L I i) (b : Heavy L J j)
    (e : (1-wt L I i)+(1-wt L J j)≤19/100) :
    93/125 < bits L Y := by
  have t := smallBudget a.1.le a.2.le b.1.le b.2.le e
  rw [bits,lt_div_iff₀ basePos]
  linarith only [t,codeInequality m a b,codeInequality (matchSwap m) b a]

#print axioms feeBound
#print axioms logEighty
#print axioms smallBudget
#print axioms smallLight
end Spectrum
