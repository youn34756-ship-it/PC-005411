import TailCap

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def atom (p : ℝ) := p*(-Real.log p)

theorem twoPick [Fintype A] (L : Law Ω) (X : Ω → A) {x y : A} (e : y≠x)
    (a b c : ℝ) :
    (∑ w, L.p w * (if X w=x then a else if X w=y then b else c)) =
      wt L X x*a+wt L X y*b+(1-wt L X x-wt L X y)*c := by
  rw [←wtPush L X (fun z => if z=x then a else if z=y then b else c),
    pickSum (wt L X) x (fun z => if z=y then b else c),
    pickSum (wt L X) y (fun _ => c),←sum_mul,wtSum,ite_eq_right (Ne.symm e)]
  ring

theorem threeMass [Fintype A] (L : Law Ω) (X : Ω → A) {x y z : A} (e : y≠x)
    (a : z≠x) (b : z≠y) :
    wt L X z ≤ 1-wt L X x-wt L X y := by
  have h := twoPick L X e 0 0 1
  simp only [mul_zero,zero_add,mul_one] at h
  rw [←h,←hitSum]
  apply sum_le_sum
  intro w _
  by_cases t : X w=z
  · simp [hit,t,a,b]
  simp only [hit,t,ite_false]
  split_ifs <;> simp [L.nonneg]

theorem groupThree [Fintype A] (L : Law Ω) (X : Ω → A) {x y : A} (e : y≠x) :
    atom (wt L X x)+atom (wt L X y)+atom (1-wt L X x-wt L X y) ≤ hnat L X := by
  unfold atom
  rw [←twoPick L X e]
  apply sum_le_sum
  intro w _
  rcases (L.nonneg w).eq_or_lt with p|p
  · rw [←p];simp
  apply mul_le_mul_of_nonneg_left _ p.le
  split
  · next v => rw [v]
  split
  · next v => rw [v]
  · next u v =>
    exact neg_le_neg (Real.log_le_log (p.trans_le (wtSelf L X w)) (threeMass L X e u v))

theorem tinyTail [Fintype A] (L : Law Ω) (X : Ω → A) (x : A)
    (q : 3439/20000≤1-wt L X x)
    (r : ∀ y, y≠x → wt L X y ≤ 379/20000) :
    93/125 < bits L X := by
  let F := fun y => if y=x then (0:ℝ) else 5*Real.log 2
  have e : (∑ w, L.p w * F (X w)) ≤ hnat L X := by
    apply sum_le_sum
    intro w _
    rcases (L.nonneg w).eq_or_lt with p|p
    · rw [←p];simp
    apply mul_le_mul_of_nonneg_left _ p.le
    have a := p.trans_le (wtSelf L X w)
    unfold F
    split
    · exact neg_nonneg.mpr (Real.log_nonpos a.le (wtMax _ _ _))
    · next t =>
      have v := Real.log_le_log a ((r _ t).trans (by norm_num : (379:ℝ)/20000≤(2^5)⁻¹))
      rw [Real.log_inv,Real.log_pow] at v
      norm_num at v
      linarith
  rw [←wtPush L X F] at e
  unfold F at e
  rw [pickSum (wt L X) x (fun _ => 5*Real.log 2),←sum_mul,wtSum] at e
  rw [bits,lt_div_iff₀ basePos]
  linarith [basePos,mul_le_mul_of_nonneg_right q basePos.le]

#print axioms twoPick
#print axioms threeMass
#print axioms groupThree
#print axioms tinyTail
end Spectrum
