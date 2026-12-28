import FiniteLaw

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def modelLoss (L : Law Ω) (X : Ω → A) (q : A → ℝ) :=
  ∑ w, L.p w * (-Real.log (q (X w)))

def gapTerm (a b : ℝ) := a * (-Real.log b) - a * (-Real.log a) + b - a

theorem gapStrict {a b : ℝ} (p : 0≤a) (q : 0≤b) (r : 0<a → 0<b) (t : a≠b) :
    0<gapTerm a b := by
  rcases p.eq_or_lt with e|e
  · subst a
    simpa [gapTerm] using q.lt_of_ne t
  have u := r e
  have v := Real.log_lt_sub_one_of_pos (div_pos u e)
    (mt (div_eq_one_iff_eq e.ne').mp (Ne.symm t))
  rw [Real.log_div u.ne' e.ne'] at v
  have w := mul_lt_mul_of_pos_right v e
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at w
  unfold gapTerm;linarith

theorem gapSum [Fintype A] (L : Law Ω) (X : Ω → A) (q : A → ℝ) (u : ∑ x, q x = 1) :
    ∑ x, gapTerm (wt L X x) (q x) = modelLoss L X q - hnat L X := by
  simp only [gapTerm,sum_sub_distrib,sum_add_distrib,wtSum,u,add_sub_cancel_right]
  exact congrArg₂ (· - ·) (wtPush L X (fun x => -Real.log (q x)))
    (wtPush L X (fun x => -Real.log (wt L X x)))

theorem wtExists (L : Law Ω) (X : Ω → A) {x : A} (p : 0<wt L X x) :
    ∃ w, 0<L.p w ∧ X w=x := by
  by_contra! e
  apply (not_le_of_gt p)
  apply sum_nonpos
  intro w h
  exact le_of_not_gt fun t => e w t (mem_filter.mp h).2

theorem gibbs [Fintype A] (L : Law Ω) (X : Ω → A) (q : A → ℝ)
    (p : ∀ x, 0≤q x) (u : ∑ x, q x = 1)
    (r : ∀ w, 0<L.p w → 0<q (X w)) :
    hnat L X ≤ modelLoss L X q ∧
    (hnat L X = modelLoss L X q → ∀ x, wt L X x=q x) := by
  have strict (x : A) (t : wt L X x≠q x) : 0<gapTerm (wt L X x) (q x) := by
    apply gapStrict (wtNonneg _ _ _) (p x) _ t
    intro a
    obtain ⟨w,b,rfl⟩ := wtExists L X a
    exact r w b
  have v (x : A) (_ : x∈univ) : 0≤gapTerm (wt L X x) (q x) := by
    by_cases t : wt L X x=q x
    · simp [gapTerm,t]
    · exact (strict x t).le
  constructor
  · rw [←sub_nonneg,←gapSum L X q u];exact sum_nonneg v
  intro e x
  by_contra t
  have a := (strict x t).trans_le (single_le_sum v (mem_univ x))
  rw [gapSum L X q u,e,sub_self] at a
  exact lt_irrefl _ a

#print axioms gapStrict
#print axioms gapSum
#print axioms wtExists
#print axioms gibbs
end Spectrum
