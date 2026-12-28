import AnalyticAtlas

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {T : Ticket} {P : Patch 3} {B : Box P.dim}
theorem lawSize {x : Space} (p : pass T x) :
    RealizedAt (target x) (T.n*T.n) := by
  obtain ⟨a,b,e⟩ := errZero.mp p.2.2
  have j : target x=gridVector (asGrid T.shape (computed T x) p.2.1 a b) := by
    funext S;rw [←rawGrid,e,mul_div_cancel_right₀ _ basePos.ne']
  rw [j];exact diagramRealized _

theorem patchLaw (g : certified T P B) {t : Vec P.dim} (m : t∈inside B) :
    sectionBody (target (P.draw t)) ∧ RealizedAt (target (P.draw t)) (T.n*T.n) ∧
    AnalyticAt ℝ (computed T ∘ P.draw) t := by
  obtain ⟨p,q⟩ := certificateSound g m
  obtain ⟨d,a,_⟩ := g.2.2.2.1 t m
  exact ⟨((sectionTest _).mpr ⟨q,T,p⟩).1,lawSize p,a.comp d⟩

def hasArc (x : Space) :=
  ∃ T : Ticket, ∃ γ : ℝ → Space, γ 0=x ∧ Function.Injective γ ∧
    ∀ᶠ t in 𝓝 (0:ℝ), AnalyticAt ℝ γ t ∧ AnalyticAt ℝ (computed T ∘ γ) t ∧
      pass T (γ t) ∧ sectionBody (target (γ t)) ∧ RealizedAt (target (γ t)) (T.n*T.n)

theorem patchArc (g : certified T P B) {t : Vec P.dim} (m : t∈inside B)
    (d : 0<P.dim) : hasArc (P.draw t) := by
  let f := fun r : ℝ => t+r • (fun _ => (1:ℝ))
  have a (r : ℝ) : AnalyticAt ℝ f r :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have e : f 0=t := by simp [f]
  have i : Function.Injective f := by
    intro r s w
    simpa [f] using congrFun w ⟨0,d⟩
  have j : Function.LeftInverse P.read P.draw := g.2.1
  refine ⟨T,P.draw ∘ f,by rw [Function.comp_apply,e],j.injective.comp i,?_⟩
  have v : ∀ᶠ r in 𝓝 (0:ℝ), f r∈inside B :=
    (a 0).continuousAt (Metric.isOpen_ball.mem_nhds (e.symm ▸ m))
  filter_upwards [v] with r h
  obtain ⟨b,l,z⟩ := patchLaw g h
  exact ⟨(g.2.2.2.1 _ h).1.comp (a r),z.comp (a r),(certificateSound g h).1,b,l⟩

theorem exceptionalCountable :
    {x : Space | (sectionBody (target x) ∧ target x∈entropic) ∧ ¬hasArc x}.Countable := by
  have u : (⋃ T : Ticket, ⋃ e : Bool, ⋃ P ∈ family 3 (equation T e),
      {P.draw 0} : Set Space).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ =>
      (familyCountable _).biUnion fun _ _ => countable_singleton _
  apply u.mono
  intro x h
  obtain ⟨⟨s,v⟩,k⟩ := h
  obtain ⟨T,g,a⟩ := codeComplete v
  obtain ⟨e,P,m,B,f,t,y⟩ := certificateExists (coordIngleton.mp s.2.2) g a
  refine mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨m,?_⟩⟩⟩⟩
  by_cases b : 0<P.dim
  · exact (k (y ▸ patchArc f t b)).elim
  have r : P.read x=0 := funext fun i => (b (Nat.zero_le i.val |>.trans_lt i.isLt)).elim
  exact (y.symm.trans (congrArg P.draw r) : x=P.draw 0)

#print axioms lawSize
#print axioms patchLaw
#print axioms patchArc
#print axioms exceptionalCountable
end Spectrum.Sheets
