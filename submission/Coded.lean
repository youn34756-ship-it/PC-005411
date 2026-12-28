import Eliminate
import PC5411Revision

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def CodeAt (s : E → List ℝ) (x : E) (f : E → ℝ) :=
  AnalyticAt ℝ f x ∧ ∃ c, trial s c=f

variable {s : E → List ℝ} {x : E} {f g : E → ℝ}

omit [CompleteSpace E] in
theorem rat (s : E → List ℝ) (x : E) (q : ℚ) :
    CodeAt s x (fun _ => (q:ℝ)) :=
  ⟨analyticAt_const,.intro (.lit q) rfl⟩

omit [CompleteSpace E] in
theorem plus (p : CodeAt s x f) (q : CodeAt s x g) :
    CodeAt s x (fun y => f y+g y) := by
  obtain ⟨a,u,rfl⟩ := p
  obtain ⟨b,v,rfl⟩ := q
  exact ⟨a.add b, .intro (.plus u v) rfl⟩

omit [CompleteSpace E] in
theorem minus (p : CodeAt s x f) (q : CodeAt s x g) :
    CodeAt s x (fun y => f y-g y) := by
  obtain ⟨a,u,rfl⟩ := p
  obtain ⟨b,v,rfl⟩ := q
  exact ⟨a.sub b,.intro (.minus u v) rfl⟩

omit [CompleteSpace E] in
theorem times (p : CodeAt s x f) (q : CodeAt s x g) :
    CodeAt s x (fun y => f y*g y) := by
  obtain ⟨a,u,rfl⟩ := p
  obtain ⟨b,v,rfl⟩ := q
  exact ⟨a.mul b,.intro (.times u v) rfl⟩

omit [CompleteSpace E] in
theorem logTerm (p : CodeAt s x f) (h : 0<f x) :
    CodeAt s x (fun y => Real.log (f y)) := by
  obtain ⟨a,u,rfl⟩ := p
  exact ⟨(analyticAt_log h).comp a,.intro (.ln u) rfl⟩

omit [CompleteSpace E] in
theorem series {ι : Type} (S : Finset ι) (u : ι → E → ℝ)
    (m : ∀ i ∈ S, CodeAt s x (u i)) : CodeAt s x (fun y => ∑ i ∈ S, u i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rat s x 0
  | @insert i S h ih =>
    simp only [Finset.sum_insert h]
    exact plus (m i (by simp)) (ih (fun j t => m j (by simp [t])))

abbrev Space := Vec 3
def inputs (x : Space) := List.ofFn x
abbrev Domain (m : ℕ) := Space × Vec m

variable {m : ℕ}
theorem pslot (x : Domain m) (i : Fin m) :
    CodeAt (params inputs) x (fun y => y.2 i) := by
  refine ⟨(analyticAt_pi_iff (f:=fun i (y : Domain m) => y.2 i)).mp analyticAt_snd i,
    .intro (.slot i) ?_⟩
  funext y
  simp only [trial,params,Function.comp_apply,Recipe.run,
    List.getElem?_append_left (by simp : i.val<(List.ofFn y.2).length)]
  simp [i.isLt]

theorem xslot (x : Domain m) (i : Fin 3) :
    CodeAt (params inputs) x (fun y => y.1 i) := by
  refine ⟨(analyticAt_pi_iff (f:=fun i (y : Domain m) => y.1 i)).mp analyticAt_fst i,
    .intro (.slot (m+i)) ?_⟩
  funext y
  simp only [trial,params,Function.comp_apply,Recipe.run,
    List.getElem?_append_right (by simp : (List.ofFn y.2).length≤m+i.val)]
  simp only [inputs,List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_ofFn,dite_eq_left i.isLt];rfl

#print axioms rat
#print axioms plus
#print axioms minus
#print axioms times
#print axioms logTerm
#print axioms series
#print axioms pslot
#print axioms xslot
end Spectrum.Sheets
