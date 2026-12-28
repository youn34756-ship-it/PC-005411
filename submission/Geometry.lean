import BaseImports
open Finset
noncomputable section
namespace Spectrum


theorem face (x z : ℝ) (ing : 4*z-3-2*x+1≤0)
    (sh : 0≤2*z-1-x) (ind : 1≤2*x) (top : x≤1) :
    z=(x+1)/2 ∧ 1/2≤x ∧ x≤1 := by
  exact ⟨by linarith,by linarith,top⟩

theorem large_tail (t q : ℝ) (ha : 19/100 ≤ t) (hb : t≤2/9)
    (hq : t-t^2/2≤q) : 3439/20000≤q := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2-t-19/100 by linarith)]

#print axioms face
#print axioms large_tail
end Spectrum
