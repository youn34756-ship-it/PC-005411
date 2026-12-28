import GridCheck

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- No real parameter in a ticket. -/
structure Ticket where
  n : ℕ
  shape : Pattern n
  steps : Fin (n+n) → Recipe
  deriving Countable

def computed (T : Ticket) (x : Space) := build T.steps (inputs x)
def test (T : Ticket) (x : Space) := err T.shape x (computed T x)

def pass (T : Ticket) (x : Space) :=
  matching T.shape ∧ live T.shape (computed T x) ∧ test T x=0

def readout (h : Vector4) : Space := ![h {2},h {2,3},h {0,2}]

theorem codeSound {x : Space} {T : Ticket} (p : pass T x) : target x∈entropic :=
  realizeGrid p.2.1 p.2.2

theorem codeComplete {x : Space} (u : target x∈entropic) :
    ∃ T : Ticket, pass T x ∧ AnalyticAt ℝ (computed T) x := by
  obtain ⟨n,v⟩ := u
  obtain ⟨D,p,e⟩ := extractDiagram v
  obtain ⟨m,l,t⟩ := encodeGrid (x:=x) p e
  let a := (x,weights D)
  obtain ⟨d,f,h⟩ := residualCode (extract D) a l
  rw [←h] at d
  have e₀ : trial (params inputs) f a=0 := by rw [h];exact t
  obtain ⟨L,i,b,c⟩ := eliminate inputs (weights D) f d e₀ (localLive (x:=a) l)
  rw [h] at c
  exact ⟨⟨n,extract D,L⟩,⟨m,b,c⟩,i⟩

def signOK (x : Space) := 4*x 2-3-2*x 0+x 1≤0

theorem sectionTest (x : Space) :
    (sectionBody (target x) ∧ target x∈entropic) ↔
      signOK x ∧ ∃ T : Ticket, pass T x := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨T,p,_⟩ := codeComplete g
    exact ⟨coordIngleton.mp h.2.2,T,p⟩
  rintro ⟨b,T,p⟩
  have v := codeSound p
  exact ⟨⟨subset_closure v,coordsSection _ _ _,coordIngleton.mpr b⟩,v⟩

theorem pc5411_discrete (h : Vector4) :
    (sectionBody h ∧ h∈entropic) ↔
      SectionEq h ∧ signOK (readout h) ∧ ∃ T : Ticket, pass T (readout h) := by
  have e (k : SectionEq h) : h=target (readout h) := section_coords h k
  constructor
  · intro z
    have k := z.1.2.1
    refine ⟨k,(sectionTest _).mp ?_⟩
    rwa [← e k]
  rintro ⟨k,w⟩
  exact (e k).symm ▸ (sectionTest _).mpr w

#print axioms codeSound
#print axioms codeComplete
#print axioms sectionTest
#print axioms pc5411_discrete
end Spectrum.Sheets
