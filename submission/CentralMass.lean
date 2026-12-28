import SmallLight

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
  {i : A} {j : B} {c : C}


def hit (L : Law Ω) (X : Ω → A) (i : A) (w : Ω) :=
  if X w=i then L.p w else 0

theorem hitSum (L : Law Ω) (X : Ω → A) (i : A) :
    ∑ w, hit L X i w=wt L X i := by rw [wt,sum_filter];rfl

theorem centralMass (m : Matching L I J Y) (z : Central L I J Y i j c) :
    wt L I i * wt L J j ≤ wt L Y c ∧
    wt L Y c ≤ 1-wt L I i-wt L J j + 2*(wt L I i*wt L J j) := by
  rw [←m.indep]
  constructor
  · apply supportSumLe
    intro w h p
    simp only [mem_filter,joinVar,Prod.mk.injEq] at h
    exact mem_filter.mpr ⟨mem_univ _,(centralEvents m z p).1 h.2.1 h.2.2⟩
  have v (w : Ω) (_ : w∈univ) : hit L Y c w ≤ L.p w - hit L I i w - hit L J j w +
      2*hit L (joinVar I J) (i,j) w := by
    rcases (L.nonneg w).eq_or_lt with p|p
    · simp [hit,←p]
    obtain ⟨g,s,t⟩ := centralEvents m z p
    by_cases x : I w=i <;> by_cases y : J w=j <;> by_cases r : Y w=c <;>
      simp [hit,x,y,r,joinVar] <;> first | linarith | grind
  have t := sum_le_sum v
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,L.total,
    hitSum,hitSum,hitSum,hitSum] at t
  exact t

theorem centralRange (m : Matching L I J Y) (z : Central L I J Y i j c)
    (a : Heavy L I i) (b : Heavy L J j)
    (e : 19/100≤(1-wt L I i)+(1-wt L J j)) :
    3439/20000 ≤ 1-wt L Y c ∧ 1-wt L Y c ≤ 2/9 := by
  obtain ⟨u,v⟩ := centralMass m z
  have t : (1-wt L I i)+(1-wt L J j) ≤ 2/9 := by linarith [a.2,b.2]
  constructor
  · apply (large_tail _ _ e t le_rfl).trans
    nlinarith [sq_nonneg (wt L I i - wt L J j)]
  nlinarith [mul_nonneg a.1.le b.1.le]

#print axioms hitSum
#print axioms centralMass
#print axioms centralRange
end Spectrum
