import CentralMass

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


theorem disjointMass (L : Law Ω) (X : Ω → A) {x y : A} (e : x≠y) :
    wt L X x ≤ 1-wt L X y := by
  rw [le_sub_iff_add_le,wt,wt,←sum_union]
  · exact (sum_le_univ_sum_of_nonneg L.nonneg).trans L.total.le
  apply disjoint_left.mpr
  intro w p q
  exact e ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2)

theorem componentCap (L : Law Ω) (X : Ω → A) {x : A}
    (p : 1/2≤wt L X x) (q : bits L X≤77/125) :
    ∀ y, y≠x → wt L X y ≤ 153/1000 := by
  intro y e
  apply (disjointMass L X e).trans
  by_contra! t
  have m := Real.binEntropy_strictMonoOn.monotoneOn
    (show (153:ℝ)/1000∈Set.Icc 0 2⁻¹ by constructor <;> norm_num)
    (show 1-wt L X x ∈ Set.Icc 0 2⁻¹ by constructor <;> linarith) t.le
  exact (binaryCap.trans_le (m.trans (atomEntropy L X x))).not_ge ((div_le_iff₀ basePos).mp q)

theorem jointCap (L : Law Ω) (X : Ω → A) (Y : Ω → B) (c : A × B)
    (p : 1/2≤wt L (joinVar X Y) c) (q : bits L X≤77/125) (r : bits L Y≤77/125) :
    ∀ t, t≠c → wt L (joinVar X Y) t ≤ 153/1000 := by
  have a (t : A × B) : wt L (joinVar X Y) t ≤ wt L X t.1 := by
    apply supportSumLe
    intro w h _
    have v : joinVar X Y w=t := by simpa using h
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst v⟩
  have b (t : A × B) : wt L (joinVar X Y) t ≤ wt L Y t.2 := wtPairLe L X Y _ _
  intro t e
  by_cases u : t.1=c.1
  · exact (b t).trans (componentCap L Y (p.trans (b c)) r _ (fun j => e (Prod.ext u j)))
  exact (a t).trans (componentCap L X (p.trans (a c)) q _ u)

#print axioms disjointMass
#print axioms componentCap
#print axioms jointCap
end Spectrum
