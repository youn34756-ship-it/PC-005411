import NeighborhoodTest

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Restriction to a rational cube. The identities on it are only tested at
    rational parameters. No realizability predicate occurs in the filters. -/
def certified (T : Ticket) (P : Patch 3) (B : Box P.dim) :=
  P.dim≤3 ∧ (∀ t, P.read (P.draw t)=t) ∧ matching T.shape ∧
  (∀ t∈inside B, AnalyticAt ℝ P.draw t ∧ AnalyticAt ℝ (computed T) (P.draw t) ∧
    live T.shape (computed T (P.draw t))) ∧
  ∀ q : RatVec P.dim, vec q∈inside B →
    test T (P.draw (vec q))=0 ∧ signOK (P.draw (vec q))

theorem certificateSound {T : Ticket} {P : Patch 3} {B : Box P.dim}
    (h : certified T P B) {t : Vec P.dim} (m : t∈inside B) :
    pass T (P.draw t) ∧ signOK (P.draw t) := by
  obtain ⟨_,_,g,a,c⟩ := h
  obtain ⟨p,u,v⟩ := a t m
  have k : ∀ᶠ s in 𝓝 t, s∈inside B :=
    eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds m)
  refine ⟨⟨g,v,?_⟩,?_⟩
  · by_contra bad
    have w := ((testAnalytic u v).comp p).continuousAt.eventually (eventually_ne_nhds bad)
    obtain ⟨q,⟨i,j⟩,_⟩ := denseNonzero (k.and w)
    exact j (c q i).1
  by_contra bad
  have w := ((signAnalytic _).comp p).continuousAt.eventually
    (lt_mem_nhds (lt_of_not_ge (show ¬ score (P.draw t)≤0 from bad)))
  obtain ⟨q,⟨i,j⟩,_⟩ := denseNonzero (k.and w)
  exact (not_lt_of_ge (show score (P.draw (vec q))≤0 from (c q i).2)) j

theorem certificateExists {x : Space} {T : Ticket} (b : signOK x) (p : pass T x)
    (a : AnalyticAt ℝ (computed T) x) :
    ∃ e : Bool, ∃ P ∈ family 3 (equation T e), ∃ B : Box P.dim,
      certified T P B ∧ P.read x∈inside B ∧ P.draw (P.read x)=x := by
  obtain ⟨e,u,v,r⟩ := localSection b T p a
  obtain ⟨P,m,d,i,y,c,h⟩ := localPatch u v
  have z : Tendsto P.draw (𝓝 (P.read x)) (𝓝 x) := by
    have w := c.continuousAt.tendsto;rw [y] at w;exact w
  obtain ⟨B,t,j⟩ := smallBox (c.eventually_analyticAt.and ((z.eventually r).and h))
  refine ⟨e,P,m,B,⟨d,i,p.1,?_,?_⟩,t,y⟩
  · intro l k
    obtain ⟨a,⟨b,v,_⟩,_⟩ := j k
    exact ⟨a,b,v⟩
  intro q k
  obtain ⟨_,⟨_,_,f⟩,g⟩ := j k
  exact f g

def catalogue : Set (Set Space) :=
  ⋃ T : Ticket, ⋃ e : Bool, ⋃ P ∈ family 3 (equation T e),
    (fun B => P.draw '' inside B) '' {B | certified T P B}

theorem catalogueCountable : catalogue.Countable :=
  countable_iUnion fun T => countable_iUnion fun e =>
    (familyCountable (equation T e)).biUnion fun _P _ => (to_countable _).image _

theorem pc5411_charts (h : Vector4) :
    (sectionBody h ∧ h∈entropic) ↔ SectionEq h ∧ readout h∈⋃₀ catalogue := by
  constructor
  · intro t
    have r := t.1.2.1
    have eq : h=target (readout h) := section_coords h r
    have u : target (readout h) ∈ entropic := eq ▸ t.2
    have j : signOK (readout h) := ((pc5411_discrete h).mp t).2.1
    obtain ⟨T,g,a⟩ := codeComplete u
    obtain ⟨e,P,m,B,v,w,y⟩ := certificateExists j g a
    refine ⟨r,Set.mem_sUnion.mpr ⟨P.draw '' inside B,?_,P.read (readout h),w,y⟩⟩
    exact mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨P,
      mem_iUnion.mpr ⟨m,B,v,rfl⟩⟩⟩⟩
  rintro ⟨r,V,p,z⟩
  unfold catalogue at p
  simp only [mem_iUnion,mem_image,mem_ofPred_eq] at p
  obtain ⟨T,_,P,_,B,g,rfl⟩ := p
  obtain ⟨i,m,y⟩ := z
  obtain ⟨t,u⟩ := certificateSound g m
  rw [pc5411_discrete]
  exact ⟨r,y ▸ u,T,y ▸ t⟩

#print axioms certificateSound
#print axioms certificateExists
#print axioms catalogueCountable
#print axioms pc5411_charts
end Spectrum.Sheets
