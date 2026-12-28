import Gibbs

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]


def condLaw (L : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (t : A × B × C) :=
  wt L (joinVar X Z) (t.1,t.2.2) * wt L (joinVar Y Z) t.2 / wt L Z t.2.2

theorem condTotal (L : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    ∑ t, condLaw L X Y Z t = 1 := by
  rw [Fintype.sum_prod_type,sum_comm,←wtSum L (joinVar Y Z)]
  apply sum_congr rfl
  rintro ⟨y,z⟩ _
  simp only [condLaw,div_eq_mul_inv,←sum_mul,wtMarginal]
  by_cases h : wt L Z z=0
  · have e := (wtNonneg L (joinVar Y Z) (y,z)).antisymm
      ((wtPairLe L Y Z y z).trans h.le)
    rw [←e,h];simp
  · field_simp

theorem conditional (L : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    bits L (joinVar X (joinVar Y Z)) + bits L Z ≤
      bits L (joinVar X Z) + bits L (joinVar Y Z) := by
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
  have j := (gibbs L T Q u (condTotal L X Y Z) v).1
  rw [e] at j
  unfold bits
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (by exact (le_sub_iff_add_le.mp j)) basePos.le

#print axioms condTotal
#print axioms conditional
end Spectrum
