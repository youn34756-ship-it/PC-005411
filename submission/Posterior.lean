import IntervalFormula

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

def posterior (L : Law Ω) (X : Ω → A) (Y : Ω → B) (w : Ω) (a : A) :=
  wt L (joinVar X Y) (a,Y w) / wt L Y (Y w)

omit [Fintype B] in
theorem posteriorSum (L : Law Ω) (X : Ω → A) (Y : Ω → B) (w : Ω) (p : 0<L.p w) :
    ∑ a, posterior L X Y w a = 1 := by
  simp only [posterior,div_eq_mul_inv,←sum_mul,wtMarginal]
  exact mul_inv_cancel₀ (p.trans_le (wtSelf L Y w)).ne'

theorem posteriorEq (L : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (d : bits L (joinVar X (joinVar Y Z)) + bits L Z =
      bits L (joinVar X Z) + bits L (joinVar Y Z)) (w : Ω) (p : 0<L.p w) :
    posterior L X (joinVar Y Z) w=posterior L X Z w := by
  let T := joinVar X (joinVar Y Z)
  let Q := condLaw L X Y Z
  have e : modelLoss L T Q =
      hnat L (joinVar X Z) + hnat L (joinVar Y Z) - hnat L Z := by
    rw [modelLoss,hnat,hnat,hnat,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rcases (L.nonneg w).eq_or_lt with h|h
    · simp [←h]
    have a := h.trans_le (wtSelf L (joinVar X Z) w)
    have b := h.trans_le (wtSelf L (joinVar Y Z) w)
    have c := h.trans_le (wtSelf L Z w)
    change L.p w * (-Real.log (wt L (joinVar X Z) (joinVar X Z w) * wt L (joinVar Y Z) (joinVar Y Z w) /
      wt L Z (Z w))) = _
    rw [Real.log_div (mul_pos a b).ne' c.ne',Real.log_mul a.ne' b.ne']
    ring
  have u (t) : 0≤Q t :=
    div_nonneg (mul_nonneg (wtNonneg _ _ _) (wtNonneg _ _ _)) (wtNonneg _ _ _)
  have v (w) (h : 0<L.p w) : 0<Q (T w) :=
    div_pos (mul_pos (h.trans_le (wtSelf L (joinVar X Z) w))
      (h.trans_le (wtSelf L (joinVar Y Z) w))) (h.trans_le (wtSelf L Z w))

  have j := (gibbs L T Q u (condTotal L X Y Z) v).2
  unfold bits at d
  rw [←add_div,←add_div,div_left_inj' basePos.ne'] at d
  have h : hnat L T = modelLoss L T Q := by rw [e];exact eq_sub_of_add_eq d
  funext a
  unfold posterior
  rw [j h (a,joinVar Y Z w)]
  change wt L (joinVar X Z) (a,Z w) * wt L (joinVar Y Z) (joinVar Y Z w) /
    wt L Z (Z w) / wt L (joinVar Y Z) (joinVar Y Z w) = _
  have b := p.trans_le (wtSelf L (joinVar Y Z) w)
  have c := p.trans_le (wtSelf L Z w)
  field_simp

#print axioms posteriorSum
#print axioms posteriorEq
end Spectrum
