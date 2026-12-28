import ConditionalModel

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


theorem independentBound [Fintype A] [Fintype B] (L : Law Ω) (X : Ω → A) (Y : Ω → B) :
    bits L (joinVar X Y) ≤ bits L X + bits L Y ∧
      (bits L (joinVar X Y) = bits L X + bits L Y →
        ∀ x y, wt L (joinVar X Y) (x,y) = wt L X x * wt L Y y) := by
  let Q := fun t : A × B => wt L X t.1 * wt L Y t.2
  have a (t) : 0≤Q t := mul_nonneg (wtNonneg _ _ _) (wtNonneg _ _ _)
  have b : ∑ t, Q t=1 := by
    rw [Fintype.sum_prod_type]
    simp only [Q,←mul_sum,wtSum,mul_one]
  have c (w) (h : 0<L.p w) : 0<Q (joinVar X Y w) :=
    mul_pos (h.trans_le (wtSelf L X w)) (h.trans_le (wtSelf L Y w))
  have j := gibbs L (joinVar X Y) Q a b c
  have e : modelLoss L (joinVar X Y) Q = hnat L X + hnat L Y := by
    rw [modelLoss,hnat,hnat,←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rcases (L.nonneg w).eq_or_lt with h|h
    · simp [←h]
    simp only [Q,joinVar,Real.log_mul (h.trans_le (wtSelf L X w)).ne'
      (h.trans_le (wtSelf L Y w)).ne']
    ring
  rw [e] at j
  unfold bits
  rw [←add_div]
  exact ⟨div_le_div_of_nonneg_right j.1 basePos.le,
    fun h x y => j.2 ((div_left_inj' basePos.ne').mp h) (x,y)⟩

theorem fiberOrder (L : Law Ω) {X : Ω → A} {Y : Ω → B}
    (d : ∀ u v, X u=X v → Y u=Y v) (w : Ω) :
    wt L X (X w) ≤ wt L Y (Y w) := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => L.nonneg i)
  intro i h
  exact mem_filter.mpr ⟨mem_univ _,d i w (mem_filter.mp h).2⟩

theorem bitOrder (L : Law Ω) {X : Ω → A} {Y : Ω → B}
    (d : ∀ u v, X u=X v → Y u=Y v) :
    bits L Y ≤ bits L X ∧
    (bits L Y = bits L X → ∀ w, 0<L.p w → wt L X (X w)=wt L Y (Y w)) := by
  let G := fun w => L.p w * (-Real.log (wt L X (X w))) - L.p w * (-Real.log (wt L Y (Y w)))
  have a (w) (_ : w∈univ) : 0≤G w := by
    rcases (L.nonneg w).eq_or_lt with p|p
    · simp [G,←p]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log (p.trans_le (wtSelf L X w)) (fiberOrder L d w))) p.le)
  have e : hnat L X-hnat L Y=∑ w, G w := by rw [hnat,hnat,←sum_sub_distrib]
  unfold bits
  refine ⟨div_le_div_of_nonneg_right (sub_nonneg.mp (e.symm ▸ sum_nonneg a)) basePos.le,?_⟩
  intro h w p
  rw [←(div_left_inj' basePos.ne').mp h,sub_self] at e
  have v := (single_le_sum a (mem_univ w)).trans e.ge
  have t := (a w (mem_univ _)).antisymm v
  have u := mul_left_cancel₀ p.ne' (sub_eq_zero.mp t.symm)
  exact Real.strictMonoOn_log.injOn (p.trans_le (wtSelf L X w))
    (p.trans_le (wtSelf L Y w)) (neg_injective u)

#print axioms independentBound
#print axioms fiberOrder
#print axioms bitOrder
end Spectrum
