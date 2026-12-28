import PatchLaws

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Finset
open scoped Classical
/-- A common finite probability space, with a separate finite range per variable. -/
def finiteLaws : Set Vector4 :=
  {h | ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (L : Law Ω)
    (A : Index → Type) (_ : ∀ i, Fintype (A i)) (X : Ω → (i : Index) → A i),
      ∀ S : Finset Index, bits L (fun w => fun i : S => X w i)=h S}

theorem sameLaws : finiteLaws=entropic := by
  ext h
  constructor
  · rintro ⟨Ω,f,u,L,A,_,X,t⟩
    let Y := fun w i => (⟨i,X w i⟩ : Σ i, A i)
    have v : vectorOf L Y=h := by
      funext S
      rw [←t]
      apply bitsSame
      intro a b
      rw [tupleEq]
      constructor
      · intro e
        funext i
        exact (Sigma.mk.inj_iff.mp (e i i.2)).2 |> eq_of_heq
      intro e i j
      exact congrArg (fun v => (⟨i,v⟩ : Σ i, A i)) (congrFun e ⟨i,j⟩)
    rw [←v];exact ⟨_,realizedVector L Y⟩
  rintro ⟨n,q⟩
  obtain ⟨L,X,w⟩ := lawOfRealized q
  have v : Nonempty (Fin n) := by
    by_contra! e
    have z := L.total;simp at z
  exact ⟨Fin n,inferInstance,v,L,fun _ => Fin n,fun _ => inferInstance,X,
    fun S => congrFun w S⟩

def info (h : Vector4) (a b : Index) (C : Finset Index) :=
  h (insert a C) + h (insert b C) - h (insert a (insert b C)) - h C

def original (h : Vector4) :=
  h∈closure finiteLaws ∧ h univ=1 ∧ (∀ i, h (univ.erase i)=1) ∧
  (∀ S, h (S.image (Equiv.swap 0 1))=h S) ∧
  (∀ S, h (S.image (Equiv.swap 2 3))=h S) ∧
  info h 0 1 ∅=0 ∧ info h 2 3 {0,1}=0 ∧
  info h 0 1 ∅ + info h 2 3 {0} + info h 2 3 {1} - info h 2 3 ∅ ≤ 0

theorem sameBody (h : Vector4) : original h ↔ sectionBody h := by
  have p : closure entropic ⊆ {h : Vector4 | h ∅=0} := by
    apply closure_minimal _ (isClosed_eq (continuous_apply _) continuous_const)
    rintro v ⟨n,j⟩
    obtain ⟨L,X,rfl⟩ := lawOfRealized j
    exact emptyZero L X
  unfold original sectionBody
  rw [sameLaws]
  have a : info h 2 3 {0,1} = h {0,1,2}+h {0,1,3}-h univ-h {0,1} := by
    unfold info
    rw [show insert (2:Index) ({0,1}:Finset Index)={0,1,2} from by decide,
      show insert (3:Index) ({0,1}:Finset Index)={0,1,3} from by decide,
      show insert (2:Index) ({0,1,3}:Finset Index)=Finset.univ from by decide]
  have j (i : Index) : info h 2 3 {i}=h {i,2}+h {i,3}-h {i,2,3}-h {i} := by
    unfold info
    have e (m : Index) : ({m,i} : Finset Index)={i,m} := by ext;simp [or_comm]
    have b : ({2,3,i} : Finset Index)={i,2,3} := by ext;simp [or_comm,or_left_comm]
    rw [b,e 2,e 3]
  rw [a,j,j]
  constructor
  · rintro ⟨c,t,g,u,v,o,b,r⟩
    exact ⟨c,⟨p c,t,g,u,v,o,b⟩,r⟩
  rintro ⟨c,⟨_,t,g,u,v,o,b⟩,r⟩
  exact ⟨c,t,g,u,v,o,b,r⟩

theorem pc5411 (h : Vector4) :
    (original h ∧ h∈finiteLaws) ↔ SectionEq h ∧ readout h∈⋃₀ catalogue := by
  rw [sameBody,sameLaws,pc5411_charts]

theorem pc5411_pointwise (h : Vector4) :
    (original h ∧ h∈finiteLaws) ↔
      SectionEq h ∧ signOK (readout h) ∧ ∃ T : Ticket, pass T (readout h) := by
  rw [sameBody,sameLaws,pc5411_discrete]

#print axioms sameLaws
#print axioms sameBody
#print axioms pc5411
#print axioms pc5411_pointwise
end Spectrum.Sheets
