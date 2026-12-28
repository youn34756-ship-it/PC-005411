import DiscreteSection

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {n : ℕ}
abbrev RatVec (n : ℕ) := Fin n → ℚ
def vec (v : RatVec n) : Vec n := fun i => v i

theorem denseNonzero {x : Vec n} {U : Set (Vec n)} (u : U∈𝓝 x) :
    ∃ v : RatVec n, vec v∈U ∧ ∀ i, vec v i≠0 := by
  obtain ⟨ε,p,d⟩ := Metric.mem_nhds_iff.mp u
  have e (i : Fin n) : ∃ q : ℚ, dist (q:ℝ) (x i)<ε ∧ (q:ℝ)≠0 := by
    by_cases t : x i<0
    · obtain ⟨q,a,b⟩ := exists_rat_btwn (sub_lt_self (x i) p)
      refine ⟨q,?_,(b.trans t).ne⟩
      rw [Real.dist_eq,abs_lt];constructor <;> linarith
    obtain ⟨q,a,b⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) p)
    refine ⟨q,?_,(lt_of_le_of_lt (le_of_not_gt t) a).ne'⟩
    rw [Real.dist_eq,abs_lt];constructor <;> linarith
  choose v h k using e
  exact ⟨v,d ((dist_pi_lt_iff p).mpr h),k⟩

theorem direction {x : Vec n} {f : Vec n → ℝ} (h : AnalyticAt ℝ f x)
    (b : ¬∀ᶠ z in 𝓝 x, f z=0) :
    ∃ v : RatVec n, (∀ i, vec v i≠0) ∧
      ¬∀ᶠ t : ℝ in 𝓝 0, f (x+t • vec v)=0 := by
  obtain ⟨ε,p,d⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let U := Metric.ball x ε
  have m : ∃ y∈U, f y≠0 := by
    by_contra! e
    exact b ((eventually_mem_set.mpr (Metric.ball_mem_nhds x p)).mono e)
  obtain ⟨y,a,e⟩ := m
  have hy : AnalyticAt ℝ f y := d a
  have k : ∀ᶠ z in 𝓝 y, z∈U ∧ f z≠0 :=
    (eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds a)).and
      (hy.continuousAt.eventually (eventually_ne_nhds e))
  have c : Tendsto (fun z => x+z) (𝓝 (y-x)) (𝓝 y) := by
    have j : Continuous (fun z => x+z) := by fun_prop
    simpa using j.tendsto (y-x)
  obtain ⟨v,⟨w,r⟩,i⟩ := denseNonzero (c.eventually k)
  refine ⟨v,i,?_⟩
  let F := fun t : ℝ => f (x+t • vec v)
  have ac : AnalyticOnNhd ℝ F (Icc 0 1) := by
    intro t l
    have u : x+t • vec v ∈ U := by
      have j := (convex_ball x ε) (Metric.mem_ball_self p) w
        (sub_nonneg.mpr l.2) l.1 (sub_add_cancel 1 t)
      simpa only [smul_add,sub_smul,one_smul,←add_assoc,sub_add_cancel] using j
    have s : AnalyticAt ℝ f (x+t • vec v) := d u
    exact s.comp (f:=fun t : ℝ => x+t • vec v)
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  intro z
  have j := ac.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => (0:ℝ)) analyticOnNhd_const
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) z (right_mem_Icc.mpr zero_le_one)
  exact r (by simpa [F] using j)

#print axioms denseNonzero
#print axioms direction
end Spectrum.Sheets
