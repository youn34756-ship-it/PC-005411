import RationalCut

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem branchCut {F : E × ℝ → ℝ} {a : E} {u : ℝ} (h : AnalyticAt ℝ F (a,u))
    (z : F (a,u)=0) (k : vert F (a,u)≠0) :
    ∃ l r : ℚ, let g := fun x => cut l r (fun t => F (x,t))
               AnalyticAt ℝ g a ∧ g a=u ∧ ∀ᶠ x in 𝓝 a, F (x,g x)=0 := by
  obtain ⟨g,hg,e,y⟩ := implicitRoot h z k
  have b : ∀ᶠ p in 𝓝 (a,u), AnalyticAt ℝ F p ∧ 0<vert F (a,u)*vert F p :=
    h.eventually_analyticAt.and
      ((continuousAt_const.mul (verticalAnalytic h).continuousAt).eventually
        (lt_mem_nhds (mul_self_pos.mpr k)))
  obtain ⟨U,i,V,j,s⟩ := mem_nhds_prod_iff.mp b
  obtain ⟨l,r,w,c⟩ := bracket j
  have gl : ∀ᶠ x in 𝓝 a, g x∈Ioo (l:ℝ) r :=
    hg.continuousAt (isOpen_Ioo.mem_nhds (e.symm ▸ w))
  have t : g =ᶠ[𝓝 a] fun x => cut l r (fun q => F (x,q)) := by
    filter_upwards [i,gl,y] with x m v d
    symm
    apply cutEq v d
    have cc : ContinuousOn (fun q => F (x,q)) (Icc (l:ℝ) r) := by
      intro q n
      have f : AnalyticAt ℝ F (x,q) := (s (show (x,q)∈U ×ˢ V from ⟨m,c n⟩)).1
      exact (f.comp (f:=fun q => (x,q)) (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
    have pos (q : ℝ) (n : q∈interior (Icc (l:ℝ) r)) :
        0<vert F (a,u)*deriv (fun q => F (x,q)) q :=
      (s (show (x,q)∈U ×ˢ V from ⟨m,c (interior_subset n)⟩)).2
    rcases lt_or_gt_of_ne k with neg|p
    · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc ..) cc fun q n =>
        (mul_pos_iff.mp (pos q n)).resolve_left (fun v => neg.not_gt v.1) |>.2)
    exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc ..) cc fun q n =>
      (mul_pos_iff.mp (pos q n)).resolve_right (fun v => p.not_gt v.1) |>.2)
  refine ⟨l,r,hg.congr t,t.eq_of_nhds.symm.trans e,?_⟩
  filter_upwards [t,y] with x x₁ x₂
  exact (congrArg (fun q => F (x,q)) x₁.symm).trans x₂

#print axioms branchCut
end Spectrum.Sheets
