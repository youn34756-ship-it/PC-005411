import FiniteRecipe

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem jets {s : E → List ℝ} {f : Recipe} {a : E} {u : ℝ}
    (h : AnalyticAt ℝ (trial (feed s) f) (a,u)) (n : ℕ) :
    ∃ g : Recipe, AnalyticAt ℝ (trial (feed s) g) (a,u) ∧
    (fun t => g.run (t::s a)) =ᶠ[𝓝 u] iteratedDeriv n (fun t => f.run (t::s a)) := by
  induction n with
  | zero => exact ⟨f,h,by simp⟩
  | succ n ih =>
    obtain ⟨g,k,r⟩ := ih
    obtain ⟨d,e⟩ := diffAnalytic k
    rw [iteratedDeriv_succ]
    exact ⟨_,d,e.trans r.deriv⟩

theorem selectLast {s : E → List ℝ} {f : Recipe} {a : E} {u : ℝ}
    (h : AnalyticAt ℝ (trial (feed s) f) (a,u)) (z : f.run (u::s a)=0)
    {V : Set ℝ} (m : V∈𝓝 u) :
    ∃ c : Recipe, AnalyticAt ℝ (trial s c) a ∧ trial s c a∈V ∧
      f.run (trial s c a::s a)=0 ∧ AnalyticAt ℝ (trial (feed s) f) (a,trial s c a) := by
  let H := fun t => f.run (t::s a)
  have hu : AnalyticAt ℝ H u :=
    h.comp (f:=fun t => (a,t)) (x:=u) (analyticAt_const.prod analyticAt_id)
  by_cases t : analyticOrderAt H u=⊤
  · have j := (show Tendsto (fun t => (a,t)) (𝓝 u) (𝓝 (a,u)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually_analyticAt
    have v : ∀ᶠ y in 𝓝 u, y∈V ∧ H y=0 ∧ AnalyticAt ℝ (trial (feed s) f) (a,y) :=
      (eventually_mem_set.mpr m).and ((analyticOrderAt_eq_top.mp t).and j)
    obtain ⟨l,r,p,w⟩ := bracket v
    have b := w (left_mem_Icc.mpr (p.1.trans p.2).le)
    exact ⟨.lit l,analyticAt_const,b⟩
  obtain ⟨n,j⟩ := ENat.ne_top_iff_exists.mp t
  have v := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hu).mp j.symm
  cases n with
  | zero => exact (v.2 (by simpa [H] using z)).elim
  | succ n =>
    obtain ⟨g,b,d⟩ := jets h n
    have h₀ : trial (feed s) g (a,u)=0 := d.eq_of_nhds.trans (v.1 n (Nat.lt_succ_self n))
    have h₁ : vert (trial (feed s) g) (a,u)≠0 := by
      simp only [vert,trial,Function.comp_apply,feed]
      rw [d.deriv.eq_of_nhds,←iteratedDeriv_succ]
      exact v.2
    obtain ⟨l,r,w,e,_⟩ := branchCut b h₀ h₁
    have eq : trial s (.solve l r g) a=u := e
    refine ⟨.solve l r g,w,?_⟩
    rw [eq]
    exact ⟨mem_of_mem_nhds m,z,h⟩

#print axioms jets
#print axioms selectLast
end Spectrum.Sheets
