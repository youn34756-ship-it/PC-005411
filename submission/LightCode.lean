import HeavyAtom

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
  {i : A} {j : B} {c : C}


def mark (i : A) (j : B) (x : A) (y : B) : Bool ⊕ A :=
  if x=i then .inl true else if y=j then .inl false else .inr x

def marked (I : Ω → A) (J : Ω → B) (Y : Ω → C) (i : A) (j : B) :=
  joinVar Y (fun w => mark i j (I w) (J w))

theorem decoding (m : Matching L I J Y) (i : A) (j : B) :
    determines L (marked I J Y i j) (joinVar I J) := by
  intro v w p q e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  change Y v=Y w at a
  change mark i j (I v) (J v)=mark i j (I w) (J w) at b
  suffices u : I v=I w by exact Prod.ext u (m.recR v w p q (Prod.ext u a))
  by_cases t : I v=i <;> by_cases r : I w=i <;> by_cases k : J v=j <;>
    by_cases l : J w=j <;> simp [mark,t,r,k,l] at b ⊢
  all_goals first | exact b | exact m.recL v w p q (Prod.ext (k.trans l.symm) a)

def tailP (L : Law Ω) (I : Ω → A) (i x : A) :=
  if x=i then 0 else wt L I x / (1-wt L I i)

theorem pickSum [Fintype A] (p : A → ℝ) (i : A) (f : A → ℝ) (u : ℝ) :
    (∑ x, p x*(if x=i then u else f x)) =
      p i*u + (∑ x, p x*f x) - p i*f i := by
  have e (x : A) :
      p x*(if x=i then u else f x) = (if x=i then p i*u-p i*f i else 0) + p x*f x := by
    split
    · subst x;ring
    · ring
  simp_rw [e,sum_add_distrib]
  simp;ring

theorem tailTotal [Fintype A] (a : Heavy L I i) :
    ∑ x, tailP L I i x = 1 := by
  have e (x : A) : tailP L I i x =
      wt L I x*(if x=i then 0 else (1-wt L I i)⁻¹) := by
    unfold tailP;split <;> simp [div_eq_mul_inv]
  simp_rw [e]
  rw [pickSum (wt L I) i (fun _ => (1-wt L I i)⁻¹),←sum_mul,wtSum]
  have u := a.1
  field_simp
  ring

def price (L : Law Ω) (I : Ω → A) (i : A) (c y : C) : Bool ⊕ A → ℝ
  | .inl v => 80/81 * (if y=c then (if v then 1 else 0) else 1/2)
  | .inr x => 1/81 * tailP L I i x

theorem priceTotal [Fintype A] (a : Heavy L I i) (c y : C) :
    ∑ z, price L I i c y z=1 := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [price,←mul_sum,tailTotal a]
  split <;> norm_num

#print axioms decoding
#print axioms pickSum
#print axioms tailTotal
#print axioms priceTotal
end Spectrum
