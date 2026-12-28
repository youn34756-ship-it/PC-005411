import RealizedPrism

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def push [Fintype A] (L : Law Ω) (X : Ω → A) : Law A :=
  ⟨wt L X,wtNonneg L X,wtSum L X⟩

theorem supportSame (L : Law Ω) {X Y : Ω → A} (h : ∀ w, 0<L.p w → X w=Y w) :
    bits L X=bits L Y := by
  suffices a : determines L X Y ∧ determines L Y X from
    (supportBits _ a.2).antisymm (supportBits _ a.1)
  constructor
  · intro v w p q e;rw [←h v p,←h w q,e]
  intro v w p q e;rw [h v p,h w q,e]

theorem pushBits [Fintype A] (L : Law Ω) (X : Ω → A) (Y : A → B) :
    bits (push L X) Y = bits L (Y ∘ X) := by
  have w (y : B) : wt (push L X) Y y=wt L (Y ∘ X) y := by
    rw [wt,wt,sum_filter,sum_filter]
    simpa only [push,mul_ite,mul_one,mul_zero,Function.comp_apply] using
      wtPush L X (fun x => if Y x=y then 1 else 0)
  simp only [bits,hnat,w]
  exact congrArg (· / Real.log 2) (wtPush L X (fun x => -Real.log (wt L (Y ∘ X) (Y x))))

theorem pushVector [Fintype A] (L : Law Ω) (X : Ω → A) (T : A → Index → B)
    (W : Ω → Index → B) (h : ∀ w, 0<L.p w → ∀ i, T (X w) i=W w i) :
    vectorOf (push L X) T=vectorOf L W := by
  funext S
  rw [vectorOf,vectorOf,pushBits]
  exact supportSame L (fun w p => funext fun i => h w p i)

theorem pushIndependent [Fintype A] [Fintype B] {L : Law Ω}
    {I : Ω → A} {J : Ω → B} {Y : Ω → C} (m : Matching L I J Y) :
    push L (joinVar I J)=productLaw (push L I) (push L J) := by
  have a : ∀ u v : Law (A × B), u.p=v.p → u=v := by
    rintro ⟨u,_,_⟩ ⟨v,_,_⟩ h
    cases (show u=v from h);rfl
  apply a
  exact funext fun t => m.indep t.1 t.2

#print axioms supportSame
#print axioms pushBits
#print axioms pushVector
#print axioms pushIndependent
end Spectrum
