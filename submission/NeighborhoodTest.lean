import PatchFamily

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def score (x : Space) := 4*x 2-3-2*x 0+x 1
def equation (T : Ticket) (edge : Bool) (x : Space) :=
  if edge then test T x + sq (score x) else test T x

theorem signAnalytic (x : Space) : AnalyticAt ℝ score x := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun z : Space => z i) x :=
    (analyticAt_pi_iff (f:=fun j (z : Space) => z j)).mp analyticAt_id i
  exact ((((analyticAt_const.mul (h 2)).sub analyticAt_const).sub
    (analyticAt_const.mul (h 0))).add (h 1))

theorem testAnalytic {T : Ticket} {x : Space} (a : AnalyticAt ℝ (computed T) x)
    (h : live T.shape (computed T x)) : AnalyticAt ℝ (test T) x :=
  (residualCode T.shape (x,computed T x) h).1.comp
    (f:=fun z => (z,computed T z)) (analyticAt_id.prod a)

theorem testNN (T : Ticket) (x : Space) : 0≤test T x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem localSection {x : Space} (s : signOK x) (T : Ticket) (p : pass T x)
    (a : AnalyticAt ℝ (computed T) x) :
    ∃ e : Bool, AnalyticAt ℝ (equation T e) x ∧ equation T e x=0 ∧
      ∀ᶠ y in 𝓝 x, AnalyticAt ℝ (computed T) y ∧ live T.shape (computed T y) ∧
        (equation T e y=0 → test T y=0 ∧ signOK y) := by
  have w := testAnalytic a p.2.1
  have u := (continuousAt_id.prodMk_nhds a.continuousAt).eventually
    (localLive (x:=(x,computed T x)) p.2.1)
  rcases (show score x≤0 from s).eq_or_lt with r|r
  · refine ⟨true,w.add ((signAnalytic x).mul (signAnalytic x)),?_,?_⟩
    · simp [equation,p.2.2,r,sq]
    filter_upwards [a.eventually_analyticAt,u] with y v l
    refine ⟨v,l,fun j => ?_⟩
    have b := (add_eq_zero_iff_of_nonneg (testNN T y) (mul_self_nonneg (score y))).mp j
    exact ⟨b.1,(show score y=0 by simpa using b.2).le⟩
  refine ⟨false,w,p.2.2,?_⟩
  filter_upwards [a.eventually_analyticAt,u,(signAnalytic x).continuousAt.eventually
    (gt_mem_nhds r)] with y v l j
  exact ⟨v,l,fun e => ⟨e,le_of_lt j⟩⟩

structure Box (n : ℕ) where
  center : RatVec n
  radius : ℚ
  deriving Countable

def inside {n : ℕ} (B : Box n) := Metric.ball (vec B.center) (B.radius:ℝ)

theorem smallBox {n : ℕ} {x : Vec n} {U : Set (Vec n)} (m : U∈𝓝 x) :
    ∃ B : Box n, x∈inside B ∧ inside B⊆U := by
  obtain ⟨ε,p,h⟩ := Metric.mem_nhds_iff.mp m
  obtain ⟨r,c,d⟩ := exists_rat_btwn (half_pos p)
  obtain ⟨v,a,_⟩ := denseNonzero (Metric.ball_mem_nhds x c)
  refine ⟨⟨v,r⟩,Metric.mem_ball.mpr ((dist_comm _ _).trans_lt a),fun y k => h ?_⟩
  change dist y (vec v)<(r:ℝ) at k
  change dist (vec v) x<(r:ℝ) at a
  exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle y (vec v) x) (by linarith))

#print axioms signAnalytic
#print axioms testAnalytic
#print axioms testNN
#print axioms localSection
#print axioms smallBox
end Spectrum.Sheets
