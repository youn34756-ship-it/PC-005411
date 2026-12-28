import FaceRealization

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def determines (L : Law Ω) (X : Ω → A) (Y : Ω → B) :=
  ∀ u v, 0<L.p u → 0<L.p v → X u=X v → Y u=Y v

theorem supportSumLe (L : Law Ω) {s t : Finset Ω}
    (h : ∀ v∈s, 0<L.p v → v∈t) : ∑ w∈s, L.p w ≤ ∑ w∈t, L.p w := by
  have e : ∑ w∈s, L.p w = ∑ w∈s.filter (fun w => 0<L.p w), L.p w := by
    symm
    apply sum_subset (filter_subset _ _)
    intro w a b
    exact le_antisymm (le_of_not_gt fun j => b (mem_filter.mpr ⟨a,j⟩)) (L.nonneg _)
  rw [e]
  exact sum_le_sum_of_subset_of_nonneg
    (fun v p => h v (mem_filter.mp p).1 (mem_filter.mp p).2) (fun i _ _ => L.nonneg i)

theorem supportBits (L : Law Ω) {X : Ω → A} {Y : Ω → B} (d : determines L X Y) :
    bits L Y ≤ bits L X := by
  apply div_le_div_of_nonneg_right _ basePos.le
  apply sum_le_sum
  intro w _
  rcases (L.nonneg w).eq_or_lt with p|p
  · simp [←p]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply neg_le_neg
  apply Real.log_le_log (p.trans_le (wtSelf L X w))
  apply supportSumLe
  intro v a b
  exact mem_filter.mpr ⟨mem_univ _,d v w b p (mem_filter.mp a).2⟩

theorem noExtra (L : Law Ω) {X : Ω → A} {Y : Ω → B}
    (d : ∀ u v, X u=X v → Y u=Y v) (e : bits L Y = bits L X) : determines L Y X := by
  intro u v p q a
  have b := (bitOrder L d).2 e u p
  by_contra t
  let s := univ.filter (fun w => X w=X u)
  have j : v∉s := fun k => t (mem_filter.mp k).2.symm
  have w : insert v s ⊆ univ.filter (fun w => Y w=Y u) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|k
    · exact mem_filter.mpr ⟨mem_univ _,a.symm⟩
    exact mem_filter.mpr ⟨mem_univ _,d _ _ (mem_filter.mp k).2⟩
  have g := sum_le_sum_of_subset_of_nonneg w (f:=L.p) (fun i _ _ => L.nonneg i)
  rw [sum_insert j] at g
  change L.p v + wt L X (X u) ≤ wt L Y (Y u) at g
  linarith

theorem inputRecover (L : Law Ω) {I : Ω → A} {J : Ω → B} {Y : Ω → C}
    (e : bits L (joinVar J Y) = bits L (joinVar I (joinVar J Y))) :
    determines L (joinVar J Y) I := by
  have t := noExtra (X:=joinVar I (joinVar J Y)) (Y:=joinVar J Y)
    L (fun _ _ h => congrArg Prod.snd h) e
  exact fun u v a b h => congrArg Prod.fst (t u v a b h)

#print axioms supportSumLe
#print axioms supportBits
#print axioms noExtra
#print axioms inputRecover
end Spectrum
