import LightCode

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]

variable {L : Law Ω} {I : Ω → A} {J : Ω → B} {Y : Ω → C}
  {i : A} {j : B} {c : C}


def Central (L : Law Ω) (I : Ω → A) (J : Ω → B) (Y : Ω → C) (i : A) (j : B) (c : C) :=
  ∃ v, 0<L.p v ∧ I v=i ∧ J v=j ∧ Y v=c

theorem centralExists (m : Matching L I J Y) (a : Heavy L I i) (b : Heavy L J j) :
    ∃ c, Central L I J Y i j c := by
  have e : 0<wt L (joinVar I J) (i,j) := by
    rw [m.indep]
    exact mul_pos (by linarith [a.2]) (by linarith [b.2])
  obtain ⟨v,t,u⟩ := wtExists L _ e
  exact ⟨Y v,v,t,congrArg Prod.fst u,congrArg Prod.snd u,rfl⟩

theorem centralEvents (m : Matching L I J Y) (z : Central L I J Y i j c)
    {w : Ω} (p : 0<L.p w) :
    (I w=i → J w=j → Y w=c) ∧
    (Y w=c → I w=i → J w=j) ∧ (Y w=c → J w=j → I w=i) := by
  obtain ⟨v,q,rfl,rfl,rfl⟩ := z
  exact ⟨fun a b => m.fn w v p q (Prod.ext a b),
    fun a b => m.recR w v p q (Prod.ext b a),
    fun a b => m.recL w v p q (Prod.ext b a)⟩

def fee := -Real.log (80/81)

def bill (L : Law Ω) (I : Ω → A) (i : A) (j : B) (x : A) (y : B) :=
  if x=i then (if y=j then fee else fee+Real.log 2)
  else if y=j then fee+Real.log 2 else
    fee + Real.log 80 - Real.log (wt L I x / (1-wt L I i))

theorem paid (m : Matching L I J Y) (a : Heavy L I i) (z : Central L I J Y i j c)
    {w : Ω} (p : 0<L.p w) :
    let u := price L I i c (Y w) (mark i j (I w) (J w))
    0<u ∧ -Real.log u=bill L I i j (I w) (J w) := by
  obtain ⟨g,s,t⟩ := centralEvents m z p
  have v := p.trans_le (wtSelf L I w)
  have b := a.1
  have h : -Real.log (80/81*(1/2))=fee+Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by norm_num),one_div,Real.log_inv,fee];ring
  by_cases x : I w=i
  · by_cases y : J w=j
    · simp [mark,bill,price,x,y,g x y,fee]
    · have r : Y w≠c := fun l => y (s l x)
      simp only [mark,bill,price,x,y,r,ite_false,ite_true]
      exact ⟨by norm_num,h⟩
  by_cases y : J w=j
  · have r : Y w≠c := fun l => x (t l y)
    simp only [mark,bill,price,x,y,r,ite_false,ite_true]
    exact ⟨by norm_num,h⟩
  simp only [mark,bill,price,x,y,tailP,ite_false]
  refine ⟨by positivity,?_⟩
  rw [Real.log_mul (by norm_num) (by positivity),fee,Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (81:ℝ)≠0),
    Real.log_div (by norm_num : (80:ℝ)≠0) (by norm_num : (81:ℝ)≠0),Real.log_one]
  ring

#print axioms centralExists
#print axioms centralEvents
#print axioms paid
end Spectrum
