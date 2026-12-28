import CodeCost

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
  {i : A} {j : B} {c : C}


def extra (L : Law Ω) (I : Ω → A) (i x : A) :=
  fee + Real.log 80 - Real.log (wt L I x / (1-wt L I i))

theorem extraAverage [Fintype A] (a : Heavy L I i) :
    ∑ x, wt L I x * extra L I i x =
      fee + Real.log 80 + hnat L I + Real.log (1-wt L I i) := by
  have v (x : A) : wt L I x * extra L I i x =
      wt L I x * (fee + Real.log 80 + Real.log (1-wt L I i)) +
        wt L I x * (-Real.log (wt L I x)) := by
    rcases (wtNonneg L I x).eq_or_lt with e|e
    · rw [←e];ring
    rw [extra,Real.log_div e.ne' a.1.ne'];ring
  simp_rw [v]
  rw [sum_add_distrib,←sum_mul,wtSum,one_mul,wtPush L I (fun x => -Real.log (wt L I x)),hnat]
  ring

theorem costRow [Fintype B] (L : Law Ω) (I : Ω → A) (J : Ω → B) (i x : A) (j : B) :
    ∑ y, wt L J y * bill L I i j x y =
      if x=i then fee+(1-wt L J j)*Real.log 2
      else wt L J j*(fee+Real.log 2) + (1-wt L J j)*extra L I i x := by
  by_cases e : x=i
  · simp only [bill,e,ite_true]
    rw [pickSum (wt L J) j (fun _ => fee+Real.log 2),←sum_mul,wtSum]
    ring
  simp only [bill,e,ite_false]
  erw [pickSum (wt L J) j (fun _ => extra L I i x),←sum_mul,wtSum]
  ring

def expectedBill (a d H : ℝ) :=
  fee+(a+d-2*a*d)*Real.log 2 + a*d*Real.log 80 + d*(H-Real.binEntropy a)

theorem billAverage [Fintype A] [Fintype B] (m : Matching L I J Y) (a : Heavy L I i) (j : B) :
    (∑ w, L.p w * bill L I i j (I w) (J w)) =
      expectedBill (1-wt L I i) (1-wt L J j) (hnat L I) := by
  erw [←wtPush L (joinVar I J) (fun t => bill L I i j t.1 t.2),Fintype.sum_prod_type]
  simp only [m.indep,mul_assoc (wt L I _),←mul_sum,costRow]
  rw [pickSum (wt L I) i (fun x => wt L J j*(fee+Real.log 2) +
    (1-wt L J j)*extra L I i x)]
  have u : ∑ x, wt L I x * (wt L J j*(fee+Real.log 2) +
      (1-wt L J j)*extra L I i x) = wt L J j*(fee+Real.log 2) +
      (1-wt L J j)*(fee + Real.log 80 + hnat L I + Real.log (1-wt L I i)) := by
    simp_rw [mul_add (wt L I _),mul_left_comm (wt L I _) (1-wt L J j)]
    rw [sum_add_distrib,←sum_mul,wtSum,one_mul,←mul_sum,extraAverage a]
  have v : 0<wt L I i := by linarith [a.2]
  rw [u,extra,Real.log_div v.ne' a.1.ne',expectedBill,Real.binEntropy,sub_sub_cancel,
    Real.log_inv,Real.log_inv]
  ring

#print axioms extraAverage
#print axioms costRow
#print axioms billAverage
end Spectrum
