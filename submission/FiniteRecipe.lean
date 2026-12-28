import RootChart

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The rational nodes are 1/(n+1). Only the indicated sequence is used. -/
def difference (f : ℝ → ℝ) (x : ℝ) :=
  limsup (fun n : ℕ => let h := 1/((n:ℝ)+1); h⁻¹*(f (x+h)-f x)) atTop

theorem differenceEq {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) :
    difference f x=deriv f x := by
  have t : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 1/((n:ℝ)+1)≠0 by positivity)⟩
  exact (h.hasStrictDerivAt.hasDerivAt.tendsto_slope_zero.comp t).limsup_eq

inductive Recipe where
  | lit (q : ℚ)
  | slot (i : ℕ)
  | plus (f g : Recipe)
  | minus (f g : Recipe)
  | times (f g : Recipe)
  | ln (f : Recipe)
  | plug (f g : Recipe)
  | diff (f : Recipe)
  | solve (l r : ℚ) (f : Recipe)
  deriving Countable

def Recipe.run : Recipe → List ℝ → ℝ
  | .lit q, _ => q
  | .slot i, s => s[i]?.getD 0
  | .plus f g, s => f.run s + g.run s
  | .minus f g, s => f.run s - g.run s
  | .times f g, s => f.run s * g.run s
  | .ln f, s => Real.log (f.run s)
  | .plug f g, s => f.run (g.run s :: s)
  | .diff f, s => difference (fun t => f.run (t::s.tail)) (s.headD 0)
  | .solve l r f, s => cut l r (fun t => f.run (t::s))

def feed (s : E → List ℝ) (p : E × ℝ) := p.2 :: s p.1

def trial (s : E → List ℝ) (c : Recipe) := c.run ∘ s

omit [CompleteSpace E] in
theorem diffAnalytic {s : E → List ℝ} {f : Recipe} {a : E} {u : ℝ}
    (h : AnalyticAt ℝ (trial (feed s) f) (a,u)) :
    AnalyticAt ℝ (trial (feed s) (.diff f)) (a,u) ∧
    (fun t => f.diff.run (t::s a)) =ᶠ[𝓝 u] deriv (fun t => f.run (t::s a)) := by
  have e : vert (trial (feed s) f) =ᶠ[𝓝 (a,u)] trial (feed s) (.diff f) := by
    filter_upwards [h.eventually_analyticAt] with p hp
    simp only [vert,trial,Function.comp_apply,feed,Recipe.run,List.tail_cons,List.headD_cons]
    symm
    apply differenceEq
    exact hp.comp (f:=fun t => (p.1,t)) (x:=p.2) (analyticAt_const.prod analyticAt_id)
  refine ⟨(verticalAnalytic h).congr e,?_⟩
  have v : Tendsto (fun t => (a,t)) (𝓝 u) (𝓝 (a,u)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [v.eventually e] with t ht
  simp only [vert,trial,Function.comp_apply,feed] at ht
  exact ht.symm

#print axioms differenceEq
#print axioms diffAnalytic
end Spectrum.Sheets
