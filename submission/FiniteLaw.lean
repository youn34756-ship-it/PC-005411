import SectionEq
import Geometry

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ w, 0≤p w
  total : ∑ w, p w=1

def wt (L : Law Ω) (X : Ω → A) (x : A) := ∑ w with X w=x, L.p w
def hnat (L : Law Ω) (X : Ω → A) :=
  ∑ w, L.p w * (-Real.log (wt L X (X w)))
def bits (L : Law Ω) (X : Ω → A) := hnat L X / Real.log 2

def joinVar (X : Ω → A) (Y : Ω → B) := fun w => (X w,Y w)

theorem basePos : 0<Real.log 2 := Real.log_pos (by norm_num)

theorem wtNonneg (L : Law Ω) (X : Ω → A) (x : A) : 0≤wt L X x :=
  sum_nonneg fun w _ => L.nonneg w

theorem wtSelf (L : Law Ω) (X : Ω → A) (w : Ω) : L.p w ≤ wt L X (X w) :=
  single_le_sum (fun t _ => L.nonneg t) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem wtSum [Fintype A] (L : Law Ω) (X : Ω → A) : ∑ x, wt L X x=1 :=
  (sum_fiberwise_of_maps_to (g:=X) (fun _ _ => mem_univ _) L.p).trans L.total

theorem wtMax (L : Law Ω) (X : Ω → A) (x : A) : wt L X x≤1 :=
  (sum_le_univ_sum_of_nonneg L.nonneg).trans L.total.le

theorem wtPush [Fintype A] (L : Law Ω) (X : Ω → A) (F : A → ℝ) :
    (∑ x, wt L X x * F x) = ∑ w, L.p w * F (X w) := by
  apply Eq.trans _ (sum_fiberwise_of_maps_to (g:=X) (fun _ _ => mem_univ _)
    (fun w => L.p w * F (X w)))
  apply sum_congr rfl
  intro x _
  rw [wt,sum_mul]
  apply sum_congr rfl
  intro w h
  rw [(mem_filter.mp h).2]

theorem wtMarginal [Fintype A] (L : Law Ω) (X : Ω → A) (Y : Ω → B) (y : B) :
    ∑ x, wt L (joinVar X Y) (x,y) = wt L Y y := by
  apply Eq.trans _ (sum_fiberwise_of_maps_to (g:=X) (s:=univ.filter (fun w => Y w=y))
    (fun _ _ => mem_univ _) L.p)
  apply sum_congr rfl
  intro x _
  unfold wt
  congr 1
  ext w
  simp [joinVar,and_comm]

theorem wtPairLe (L : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :
    wt L (joinVar X Y) (x,y) ≤ wt L Y y := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => L.nonneg w)
  intro w h
  simp only [mem_filter,joinVar,Prod.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.2⟩

theorem wtSame (L : Law Ω) {X : Ω → A} {Y : Ω → B}
    (e : ∀ u v, X u=X v ↔ Y u=Y v) (w : Ω) :
    wt L X (X w) = wt L Y (Y w) := by
  unfold wt
  congr 1
  ext v
  simp only [mem_filter,e]

theorem bitsSame (L : Law Ω) {X : Ω → A} {Y : Ω → B}
    (e : ∀ u v, X u=X v ↔ Y u=Y v) : bits L X = bits L Y := by
  simp only [bits,hnat,wtSame L e]

#print axioms basePos
#print axioms wtNonneg
#print axioms wtSelf
#print axioms wtSum
#print axioms wtMax
#print axioms wtPush
#print axioms wtMarginal
#print axioms wtPairLe
#print axioms wtSame
#print axioms bitsSame
end Spectrum
