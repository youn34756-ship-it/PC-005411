import BillAverage

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
  {i : A} {j : B} {c : C}


def modelPrice (L : Law Ω) (I : Ω → A) (Y : Ω → C) (i : A) (c : C)
    (t : C × (Bool ⊕ A)) :=
  wt L Y t.1 * price L I i c t.1 t.2

theorem codeInequality [Fintype A] [Fintype B] [Fintype C]
    (m : Matching L I J Y) (a : Heavy L I i) (b : Heavy L J j) :
    Real.log 2 ≤ hnat L Y + expectedBill (1-wt L I i) (1-wt L J j) (1/2*Real.log 2) := by
  obtain ⟨c,z⟩ := centralExists m a b
  let Q := modelPrice L I Y i c
  let X := marked I J Y i j
  have q (t : C × (Bool ⊕ A)) : 0≤Q t := by
    apply mul_nonneg (wtNonneg _ _ _)
    rcases t with ⟨y,u|x⟩
    · simp only [price];split_ifs <;> norm_num
    · simp only [price,tailP]
      split
      · simp
      · exact mul_nonneg (by norm_num) (div_nonneg (wtNonneg _ _ _) a.1.le)
  have t : ∑ x, Q x=1 := by
    rw [Fintype.sum_prod_type]
    simp only [Q,modelPrice,←mul_sum,priceTotal a,mul_one,wtSum]
  have r (w) (p : 0<L.p w) : 0<Q (X w) :=
    mul_pos (p.trans_le (wtSelf L Y w)) (paid m a z p).1
  have e : modelLoss L X Q = hnat L Y + ∑ w, L.p w*bill L I i j (I w) (J w) := by
    rw [modelLoss,hnat,←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rcases (L.nonneg w).eq_or_lt with p|p
    · rw [←p];ring
    have u := paid m a z p
    change L.p w * (-Real.log (wt L Y (Y w)*price L I i c (Y w) (mark i j (I w) (J w)))) = _
    rw [Real.log_mul (p.trans_le (wtSelf L Y w)).ne' u.1.ne',neg_add,u.2,mul_add]
  have y := supportBits L (decoding m i j)
  rw [m.full,bits,le_div_iff₀ basePos,one_mul] at y
  have g := y.trans (gibbs L X Q q t r).1
  rw [e,billAverage m a,(div_eq_iff basePos.ne').mp m.left] at g
  exact g

#print axioms codeInequality
end Spectrum
