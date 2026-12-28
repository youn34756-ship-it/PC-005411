import GainBounds

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

theorem logHalf : (1:ℝ)/2≤Real.log 2 := by
  have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at v;linarith

theorem coinNonneg {p : ℝ} (a : 0≤p) (b : p≤1) : 0≤coin p :=
  div_nonneg (Real.binEntropy_nonneg a b) basePos.le

theorem coinUpper (n : ℕ) {p : ℝ} (a : 0≤p) (b : p≤((2:ℝ)^n)⁻¹)
    (h : ((2:ℝ)^n)⁻¹≤2⁻¹) : coin p ≤ ((2:ℝ)^n)⁻¹ * ((n:ℝ)+2) := by
  let u := ((2:ℝ)^n)⁻¹
  have j : 0≤u := by unfold u;positivity
  have k : 0<1-u := by unfold u;linarith
  have e := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨a,b.trans h⟩ ⟨j,h⟩ b
  apply (div_le_div_of_nonneg_right e basePos.le).trans
  have t := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (inv_pos.mpr k)) k.le
  rw [sub_mul,inv_mul_cancel₀ k.ne'] at t
  rw [div_le_iff₀ basePos]
  change Real.binEntropy u≤u*((n:ℝ)+2)*Real.log 2
  rw [Real.binEntropy,show Real.log u⁻¹ = n*Real.log 2 by unfold u;rw [inv_inv,Real.log_pow]]
  linarith only [t,mul_le_mul_of_nonneg_right logHalf j]

theorem budgetLeft {p q : ℝ} (a : p∈Set.Icc (0:ℝ) (1/256))
    (b : q∈Set.Icc (0:ℝ) (1/64)) :
    1/8 ≤ 1/2 - 2*coin p - 2*coin q ∧ 1/2 - 2*coin p - 2*coin q ≤ 1/2 := by
  have u := coinUpper 8 a.1 (by norm_num;linarith [a.2]) (by norm_num)
  have v := coinUpper 6 b.1 (by norm_num;linarith [b.2]) (by norm_num)
  norm_num at u v
  have w := coinNonneg a.1 (by linarith [a.2])
  have t := coinNonneg b.1 (by linarith [b.2])
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem freeBits (t k : ℝ) :
    faceBits k ((t-k)/2) = shape t (t+k) (2*t) (3*t/2+k/2) := by
  funext S
  rcases allSubsets S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp +decide [shape,faceBits,carry]
  all_goals ring

theorem freeBlock {t k : ℝ} (a : 0≤k) (b : k≤t) (c : t≤1) :
    RealizedAt (shape t (t+k) (2*t) (3*t/2+k/2)) 64 := by
  rw [←freeBits]
  have u (S) := carryBits S a (b.trans c)
  have v (S) := carryBits S (by linarith : 0≤(t-k)/2) (by linarith)
  exact combineRealizations (combineRealizations (u _) (u _))
    (combineRealizations (combineRealizations (v _) (v _)) (combineRealizations (v _) (v _)))

#print axioms logHalf
#print axioms coinNonneg
#print axioms coinUpper
#print axioms budgetLeft
#print axioms freeBits
#print axioms freeBlock
end Spectrum
