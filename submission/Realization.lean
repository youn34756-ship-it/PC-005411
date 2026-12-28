import SectionLaw

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def entropic : Set Vector4 := {h | ∃ n, RealizedAt h n}

def Ingleton (h : Vector4) :=
  (h {0}+h {1}-h {0,1}-h ∅) +
    (h {0,2}+h {0,3}-h {0,2,3}-h {0}) +
    (h {1,2}+h {1,3}-h {1,2,3}-h {1}) -
    (h {2}+h {3}-h {2,3}-h ∅) ≤ 0

def sectionBody (h : Vector4) := h∈closure entropic ∧ SectionEq h ∧ Ingleton h

theorem transportBits [Fintype B] (L : Law Ω) (R : Law B) (e : Ω ≃ B)
    (p : ∀ w, R.p (e w) = L.p w) {X : Ω → A} {Y : B → C}
    (h : ∀ v w, X v=X w ↔ Y (e v)=Y (e w)) : bits L X=bits R Y := by
  unfold bits hnat
  rw [←e.sum_comp (fun w => R.p w * (-Real.log (wt R Y (Y w))))]
  congr 1
  apply sum_congr rfl
  intro w _
  have u : wt L X (X w) = wt R Y (Y (e w)) := by
    rw [wt,wt,sum_filter,sum_filter,←e.sum_comp (fun t => if Y t=Y (e w) then R.p t else 0)]
    apply sum_congr rfl
    intro v _
    simp only [p,h]
  rw [p,u]

theorem realizedVector [Nonempty Ω] (L : Law Ω) (X : Ω → Index → A) :
    RealizedAt (vectorOf L X) (Fintype.card Ω) := by
  let e := Fintype.equivFin Ω
  let p := fun i => L.p (e.symm i)
  let R : Law (Fin (Fintype.card Ω)) :=
    ⟨p,fun _ => L.nonneg _,(e.symm.sum_comp L.p).trans L.total⟩
  let label := fun i (w : Ω) => Function.invFun (fun u => X u i) (X w i)
  let Y : Table (Fintype.card Ω) := fun v i => e (label i (e.symm v))
  have a (i w) : X (label i w) i=X w i :=
    Function.invFun_eq (f:=fun u => X u i) ⟨w,rfl⟩
  have b (v w i) : X v i=X w i ↔ Y (e v) i=Y (e w) i := by
    simp only [Y,Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro t;unfold label;rw [t]
    · intro t
      exact (a i v).symm.trans ((congrArg (fun u => X u i) t).trans (a i w))
  refine ⟨Y,R.p,R.nonneg,R.total,?_⟩
  intro S
  rw [tableBits]
  symm
  apply transportBits L R e (by intro w;change p (e w)=_;simp [p])
  intro v w
  rw [tupleEq,tupleEq]
  simp only [b]

#print axioms transportBits
#print axioms realizedVector
end Spectrum
