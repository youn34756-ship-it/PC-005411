import EntropyCone

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

abbrev Square := Bool × Bool

def squareLaw : Law Square where
  p := fun _ => 1/4
  nonneg := by intro;norm_num
  total := by norm_num [Square]

def xorColumn (k : Index) (w : Square) (i : Index) :=
  if i=0 then w.1 else if i=1 then w.2 else if i=k then w.1 ^^ w.2 else false

def rankXor (k : Index) (S : Finset Index) := min (S ∩ {0,1,k}).card 2

def partners (k : Index) (S : Finset Index) (u : Square) :=
  univ.filter fun w : Square => ∀ i∈S, xorColumn k w i=xorColumn k u i

set_option maxHeartbeats 1800000 in
theorem countXor : ∀ (k : Index), (k=2 ∨ k=3) → ∀ (S : Finset Index) (u : Square),
    (partners k S u).card * 2^rankXor k S = 4 := by
  decide

theorem xorMass (k : Index) (h : k=2 ∨ k=3) (S : Finset Index) (u : Square) :
    wt squareLaw (tupleOf (xorColumn k) S) (tupleOf (xorColumn k) S u) =
      ((2:ℝ)^rankXor k S)⁻¹ := by
  have t : ((partners k S u).card:ℝ)*2^rankXor k S=4 := by exact_mod_cast countXor k h S u
  unfold wt
  apply Eq.trans (b:=∑ w∈partners k S u, squareLaw.p w)
  · apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp [partners,tupleEq]
  simp only [squareLaw,sum_const,nsmul_eq_mul]
  rw [←one_div,eq_div_iff (by positivity)]
  linarith

theorem xorRank (k : Index) (h : k=2 ∨ k=3) (S : Finset Index) :
    vectorOf squareLaw (xorColumn k) S = (rankXor k S : ℝ) := by
  rw [vectorOf,bits,hnat]
  simp_rw [xorMass k h S,Real.log_inv,neg_neg,Real.log_pow]
  rw [←sum_mul,squareLaw.total,one_mul,mul_div_cancel_right₀ _ basePos.ne']

#print axioms countXor
#print axioms xorMass
#print axioms xorRank
end Spectrum
