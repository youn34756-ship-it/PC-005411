import Recipes

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {n : ℕ} {a : E}

theorem eliminate (s : E → List ℝ) (v : Vec n) (f : Recipe)
    (h : AnalyticAt ℝ (trial (params s) f) (a,v)) (z : trial (params s) f (a,v)=0)
    {U : Set (E × Vec n)} (m : U∈𝓝 (a,v)) :
    ∃ L : Fin n → Recipe, AnalyticAt ℝ (fun x => build L (s x)) a ∧
      (a,build L (s a))∈U ∧ trial (params s) f (a,build L (s a))=0 := by
  induction n generalizing f with
  | zero =>
    let L : Fin 0 → Recipe := fun i => i.elim0
    have e : (fun x => build L (s x)) = fun _ => v := funext fun _ => Subsingleton.elim _ _
    refine ⟨L,by rw [e];exact analyticAt_const,?_⟩
    rw [show build L (s a)=v from congrFun e a]
    exact ⟨mem_of_mem_nhds m,z⟩
  | succ n ih =>
    let w : Vec n := fun i => v i.succ
    let b := (a,w)
    have i : insertHead (b,v 0)=(a,v) := insertId v a
    have eq : trial (feed (params (n:=n) s)) f =
        trial (params s) f ∘ insertHead := by rw [←insertEnv];rfl
    have hc : AnalyticAt ℝ (trial (feed (params s)) f) (b,v 0) := by
      rw [eq];exact h.comp_of_eq insertAnalytic i
    have zz : f.run (v 0::params s b)=0 := by
      change trial (feed (params s)) f (b,v 0)=0
      rw [eq,Function.comp_apply,i,z]
    have q : insertHead ⁻¹' U ∈ 𝓝 (b,v 0) :=
      insertAnalytic.continuousAt (i.symm ▸ m : U∈𝓝 (insertHead (b,v 0)))
    obtain ⟨V,o,W,y,j⟩ := mem_nhds_prod_iff.mp (eventually_eventually_nhds.mpr q)
    obtain ⟨c,d,t,k,l⟩ := selectLast hc zz y
    let G := fun x : E × Vec n => (x,trial (params s) c x)
    have cg : AnalyticAt ℝ G b := analyticAt_id.prod d
    have r : trial (params (n:=n) s) (.plug f c)=trial (feed (params s)) f ∘ G := by
      funext x;simp only [trial,Function.comp_apply,Recipe.run,feed,G]
    have gd : AnalyticAt ℝ (trial (params s) (.plug f c)) b := by rw [r];exact l.comp (f:=G) cg
    have gz : trial (params s) (.plug f c) b=0 := by rw [r];exact k
    have extra : ∀ᶠ x in 𝓝 b, insertHead (G x)∈U ∧ AnalyticAt ℝ (trial (params s) c) x :=
      by
        have r₁ := mem_of_mem_nhds o
        have r₂ : insertHead ⁻¹' U ∈ 𝓝 (G b) := j (show G b∈V ×ˢ W from ⟨r₁,t⟩)
        exact (cg.continuousAt.eventually (eventually_mem_set.mpr r₂)).and d.eventually_analyticAt
    obtain ⟨L,p,⟨e,b'⟩,z'⟩ := ih w (.plug f c) gd gz extra
    refine ⟨Fin.cons c L,?_,?_⟩
    · simp only [buildCons]
      exact pointAnalytic (b'.comp (f:=fun x => (x,build L (s x))) (analyticAt_id.prod p)) p
    rw [buildCons]
    rw [r,eq] at z'
    exact ⟨e,z'⟩

#print axioms eliminate
end Spectrum.Sheets
