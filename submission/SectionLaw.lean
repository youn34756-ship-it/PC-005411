import LawEntropy

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


def tupleOf (X : Ω → Index → A) (S : Finset Index) :=
  fun w => fun i : S => X w i

def vectorOf (L : Law Ω) (X : Ω → Index → A) : Vector4 :=
  fun S => bits L (tupleOf X S)

omit [Fintype Ω] in
theorem tupleEq (X : Ω → Index → A) (S : Finset Index) (v w : Ω) :
    tupleOf X S v=tupleOf X S w ↔ ∀ i∈S, X v i=X w i := by
  exact ⟨fun h i e => congrFun h ⟨i,e⟩,fun h => funext fun i => h i i.property⟩

theorem tableBits {n : ℕ} (L : Law (Fin n)) (X : Table n) (S : Finset Index) :
    natH X S L.p / Real.log 2 = vectorOf L X S := by
  have t := sum_fiberwise_of_maps_to (g:=tupleOf X S)
    (t:=cells X S) (s:=univ)
    (fun w hw => mem_image.mpr ⟨w,hw,rfl⟩)
    (fun w => L.p w * (-Real.log (wt L (tupleOf X S) (tupleOf X S w))))
  rw [vectorOf,bits,hnat,←t]
  congr 1
  apply sum_congr rfl
  intro y _
  have e : wt L (tupleOf X S) y = mass X S L.p y := by
    unfold wt mass tupleOf
    congr 1
    ext w;simp
  rw [←e,wt,sum_mul]
  apply sum_congr (by ext i;simp)
  intro w hw
  have a : tupleOf X S w=y := by simpa using hw
  rw [a]
  rfl

theorem lawOfRealized {h : Vector4} {n : ℕ} (v : RealizedAt h n) :
    ∃ (L : Law (Fin n)) (X : Table n), vectorOf L X = h := by
  obtain ⟨X,p,q,r,t⟩ := v
  let L : Law (Fin n) := ⟨p,q,r⟩
  exact ⟨L,X,funext (fun S => (tableBits L X S).symm.trans (t S))⟩

theorem vectorSingleton (L : Law Ω) (X : Ω → Index → A) (i : Index) :
    vectorOf L X {i} = bits L (fun w => X w i) := by
  apply bitsSame
  intro u v
  simp [tupleEq]

theorem vectorPair (L : Law Ω) (X : Ω → Index → A) (i j : Index) :
    vectorOf L X {i,j} = bits L (joinVar (fun w => X w i) (fun w => X w j)) := by
  apply bitsSame
  intro u v
  simp [tupleEq,joinVar]

theorem vectorTriple (L : Law Ω) (X : Ω → Index → A) (i j k : Index) :
    vectorOf L X {i,j,k} =
      bits L (joinVar (fun w => X w i) (joinVar (fun w => X w j) (fun w => X w k))) := by
  apply bitsSame
  intro u v
  simp [tupleEq,joinVar]

#print axioms tupleEq
#print axioms tableBits
#print axioms lawOfRealized
#print axioms vectorSingleton
#print axioms vectorPair
#print axioms vectorTriple
end Spectrum
