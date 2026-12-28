import Posterior

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype C]

theorem statisticBound (L : Law Ω) (X : Ω → A) (Y : Ω → B) (U : Ω → C)
    (f : C → A → ℝ) (e : ∀ w, f (U w)=posterior L X Y w)
    (r : ∀ c a, 0≤f c a) :
    bits L (joinVar X U) + bits L Y ≤ bits L (joinVar X Y) + bits L U := by
  let Q := fun t : A × C => wt L U t.2 * f t.2 t.1
  have q (t) : 0≤Q t := mul_nonneg (wtNonneg _ _ _) (r _ _)
  have t : ∑ i, Q i=1 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [Q,←mul_sum]
    rw [wtPush L U (fun c => ∑ a, f c a),←L.total]
    apply sum_congr rfl
    intro w _
    rcases (L.nonneg w).eq_or_lt with p|p
    · simp [←p]
    rw [e,posteriorSum L X Y w p,mul_one]
  have v (w) (p : 0<L.p w) : 0<Q (joinVar X U w) := by
    simp only [Q,joinVar,e,posterior]
    exact mul_pos (p.trans_le (wtSelf L U w)) (div_pos
      (p.trans_le (wtSelf L (joinVar X Y) w)) (p.trans_le (wtSelf L Y w)))
  have g := (gibbs L (joinVar X U) Q q t v).1
  have m : modelLoss L (joinVar X U) Q = hnat L (joinVar X Y) + hnat L U - hnat L Y := by
    rw [modelLoss,hnat,hnat,hnat,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    rcases (L.nonneg w).eq_or_lt with p|p
    · simp [←p]
    have a := p.trans_le (wtSelf L U w)
    have b := p.trans_le (wtSelf L (joinVar X Y) w)
    have c := p.trans_le (wtSelf L Y w)
    change L.p w * -Real.log (wt L U (U w) * f (U w) (X w)) = _
    rw [e,posterior]
    change L.p w * -Real.log (wt L U (U w) * (wt L (joinVar X Y) (joinVar X Y w) /
      wt L Y (Y w))) = _
    rw [Real.log_mul a.ne' (div_pos b c).ne',Real.log_div b.ne' c.ne']
    ring
  rw [m] at g
  unfold bits
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mp g) basePos.le

#print axioms statisticBound
end Spectrum
