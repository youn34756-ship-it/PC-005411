import DropDimension

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {n : ℕ}

structure Patch (n : ℕ) where
  dim : ℕ
  draw : Vec dim → Vec n
  read : Vec n → Vec dim

def whole (n : ℕ) : Patch n := ⟨n,id,id⟩

def extendPatch (s : Slice n) (f : Vec (n+1) → ℝ) (P : Patch n) : Patch (n+1) :=
  ⟨P.dim,rise s f ∘ P.draw,P.read ∘ down s.v⟩

def family : (n : ℕ) → (Vec n → ℝ) → Set (Patch n)
  | 0,_ => {whole 0}
  | n+1,f => insert (whole (n+1))
      (⋃ s : Slice n, extendPatch s f '' family n (f ∘ rise s f))

theorem familyCountable (f : Vec n → ℝ) : (family n f).Countable := by
  induction n with
  | zero => rw [family];exact countable_singleton _
  | succ n ih =>
    rw [family]
    exact (countable_iUnion fun s => (ih _).image _).insert _

def through (f : Vec n → ℝ) (x : Vec n) (P : Patch n) :=
  P.dim≤n ∧ (∀ y, P.read (P.draw y)=y) ∧ P.draw (P.read x)=x ∧
    AnalyticAt ℝ P.draw (P.read x) ∧
    (∀ᶠ y in 𝓝 (P.read x), f (P.draw y)=0)

theorem localPatch {x : Vec n} {f : Vec n → ℝ} (h : AnalyticAt ℝ f x) (z : f x=0) :
    ∃ P∈family n f, through f x P := by
  induction n with
  | zero =>
    refine ⟨whole 0,by simp [family],le_rfl,fun y => rfl,rfl,analyticAt_id,?_⟩
    exact Eventually.of_forall fun y => (congrArg f (Subsingleton.elim _ x)).trans z
  | succ n ih =>
    rw [family]
    by_cases a : ∀ᶠ y in 𝓝 x, f y=0
    · exact ⟨whole _,mem_insert _ _,le_rfl,fun y => rfl,rfl,analyticAt_id,a⟩
    obtain ⟨s,k,e,p⟩ := dropDim h z a
    have v : AnalyticAt ℝ (f ∘ rise s f) (down s.v x) := h.comp_of_eq p e
    obtain ⟨P,m,b,y,r,j,t⟩ := ih v ((congrArg f e).trans z)
    refine ⟨extendPatch s f P, Or.inr (mem_iUnion.mpr ⟨s,P,m,rfl⟩),
      Nat.le_succ_of_le b,?_,?_,?_,t⟩
    · intro i
      change P.read (down s.v (rise s f (P.draw i)))=i
      unfold rise; rw [downUp k];exact y i
    · change rise s f (P.draw (P.read (down s.v x)))=x
      rw [r,e]
    exact p.comp_of_eq j r

#print axioms familyCountable
#print axioms localPatch
end Spectrum.Sheets
