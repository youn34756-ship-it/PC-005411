import Projection

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {n : ℕ}
structure Slice (n : ℕ) where
  v : RatVec (n+1)
  order : ℕ
  lo : ℚ
  hi : ℚ
  deriving Countable

def rise (b : Slice n) (f : Vec (n+1) → ℝ) (x : Vec n) :=
  ray b.v (x,cut b.lo b.hi (fun t => slopeN (f ∘ ray b.v) b.order (x,t)))

theorem dropDim {f : Vec (n+1) → ℝ} {x : Vec (n+1)} (h : AnalyticAt ℝ f x)
    (z : f x=0) (b : ¬∀ᶠ y in 𝓝 x, f y=0) :
    ∃ s : Slice n, vec s.v 0≠0 ∧ rise s f (down s.v x)=x ∧
      AnalyticAt ℝ (rise s f) (down s.v x) := by
  obtain ⟨v,k,t⟩ := direction h b
  let a := down v x
  let u := height v x
  let H := f ∘ ray v
  let F := fun s => H (a,s)
  have m : ray v (a,u)=x := upDown (k 0) x
  have j : AnalyticAt ℝ H (a,u) := h.comp_of_eq (rayAnalytic v _) m
  have ac : AnalyticAt ℝ F u := j.comp (f:=fun s => (a,s)) (analyticAt_const.prod analyticAt_id)
  have y : F u=0 := (congrArg f m).trans z
  have g : analyticOrderAt F u ≠ ⊤ := by
    intro w
    apply t
    have e : Tendsto (fun t : ℝ => u+t) (𝓝 0) (𝓝 u) := by
      have c : Continuous (fun t : ℝ => u+t) := by fun_prop
      simpa using c.tendsto 0
    filter_upwards [e.eventually (analyticOrderAt_eq_top.mp w)] with q hq
    have r : ray v (a,u+q)=x+q • vec v := by
      change point 0 a+(u+q) • vec v=_
      rw [add_smul,←add_assoc,show point 0 a+u • vec v=x from m]
    rw [←r];exact hq
  obtain ⟨d,jd⟩ := ENat.ne_top_iff_exists.mp g
  obtain ⟨o,p⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ac).mp jd.symm
  cases d with
  | zero => exact (p (by simpa using y)).elim
  | succ d =>
    have r : vert (slopeN H d) (a,u)≠0 := by
      rw [iteratedDeriv_succ] at p
      exact p
    obtain ⟨l,q,w,e,_⟩ := branchCut (slopeAnalytic j d) (o d (Nat.lt_succ_self d)) r
    let s : Slice n := ⟨v,d,l,q⟩
    let R := fun x => cut l q (fun t => slopeN H d (x,t))
    refine ⟨s,k 0,?_,?_⟩
    · change ray v (a,R a)=x
      rw [show R a=u from e,m]
    exact (rayAnalytic v (a,R a)).comp (f:=fun x => (x,R x)) (analyticAt_id.prod w)

#print axioms dropDim
end Spectrum.Sheets
