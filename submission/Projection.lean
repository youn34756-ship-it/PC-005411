import Directions

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {n : ℕ}
def ray (v : RatVec (n+1)) (p : Vec n × ℝ) : Vec (n+1) := point 0 p.1 + p.2 • vec v
def height (v : RatVec (n+1)) (x : Vec (n+1)) := x 0 / vec v 0
def down (v : RatVec (n+1)) (x : Vec (n+1)) : Vec n :=
  fun i => x i.succ-height v x * vec v i.succ

theorem rayAnalytic (v : RatVec (n+1)) (p : Vec n × ℝ) :
    AnalyticAt ℝ (ray v) p :=
  (pointAnalytic analyticAt_const analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)

theorem upDown {v : RatVec (n+1)} (h : vec v 0≠0) (x : Vec (n+1)) :
    ray v (down v x,height v x)=x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [ray,point,height,div_mul_cancel₀ _ h]
  | succ i => simp [ray,down,point]

theorem downUp {v : RatVec (n+1)} (h : vec v 0≠0) (x : Vec n) (t : ℝ) :
    down v (ray v (x,t))=x := by
  funext i
  simp [down,ray,point,height,mul_div_cancel_right₀ _ h]

theorem downAnalytic {v : RatVec (n+1)} (h : vec v 0≠0) (x : Vec (n+1)) :
    AnalyticAt ℝ (down v) x := by
  have a (i : Fin (n+1)) : AnalyticAt ℝ (fun z : Vec (n+1) => z i) x :=
    (analyticAt_pi_iff (f:=fun j (z : Vec (n+1)) => z j)).mp analyticAt_id i
  exact (analyticAt_pi_iff (f:=fun i z => down v z i)).mpr fun i =>
    (a i.succ).sub (((a 0).div analyticAt_const h).mul analyticAt_const)

def slopeN (F : E × ℝ → ℝ) (n : ℕ) (p : E × ℝ) :=
  iteratedDeriv n (fun t => F (p.1,t)) p.2

omit [CompleteSpace E] in
theorem slopeAnalytic {F : E × ℝ → ℝ} {p : E × ℝ}
    (a : AnalyticAt ℝ F p) (m : ℕ) : AnalyticAt ℝ (slopeN F m) p := by
  induction m with
  | zero => rw [show slopeN F 0=F from funext fun q => by simp [slopeN]];exact a
  | succ m ih =>
    have e : slopeN F (m+1) = vert (slopeN F m) := by
      funext z;simp only [slopeN,vert,iteratedDeriv_succ]
    rw [e];exact verticalAnalytic ih

#print axioms rayAnalytic
#print axioms upDown
#print axioms downUp
#print axioms downAnalytic
#print axioms slopeAnalytic
end Spectrum.Sheets
