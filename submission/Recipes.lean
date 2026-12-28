import ScalarStep

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Vec (n : ℕ) := Fin n → ℝ
def params {n : ℕ} (s : E → List ℝ) (z : E × Vec n) := List.ofFn z.2 ++ s z.1

def point {n : ℕ} (t : ℝ) (v : Vec n) : Vec (n+1) := Fin.cons t v

def build : {n : ℕ} → (Fin n → Recipe) → List ℝ → Vec n
  | 0,_,_ => fun i => i.elim0
  | _+1,L,s =>
    let v := build (fun i => L i.succ) s
    point ((L 0).run (List.ofFn v ++ s)) v

variable {n : ℕ} {a : E}

theorem buildCons (L : Fin n → Recipe) (c : Recipe) (s : List ℝ) :
    build (n:=n+1) (Fin.cons c L) s=point (c.run (List.ofFn (build L s) ++ s)) (build L s) := by
  rw [build];simp

omit [CompleteSpace E] in
theorem pointAnalytic {t : E → ℝ} {v : E → Vec n}
    (h : AnalyticAt ℝ t a) (k : AnalyticAt ℝ v a) :
    AnalyticAt ℝ (fun x => point (t x) (v x)) a := by
  refine (analyticAt_pi_iff (f:=fun i x => point (t x) (v x) i)).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => simpa only [point,Fin.cons_zero] using h
  | succ i =>
    simp only [point,Fin.cons_succ]
    exact (analyticAt_pi_iff (f:=fun j x => v x j)).mp k i

def insertHead (z : (E × Vec n) × ℝ) : E × Vec (n+1) :=
  (z.1.1,point z.2 z.1.2)

omit [CompleteSpace E] in
theorem insertAnalytic {z : (E × Vec n) × ℝ} :
    AnalyticAt ℝ insertHead z :=
  (analyticAt_fst.comp analyticAt_fst).prod
    (pointAnalytic analyticAt_snd (analyticAt_snd.comp analyticAt_fst))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem insertEnv (s : E → List ℝ) :
    params (n:=n+1) s ∘ insertHead = feed (params (n:=n) s) := by
  funext z
  simp [params,feed,insertHead,point,List.ofFn_succ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem insertId (v : Vec (n+1)) (a : E) :
    insertHead ((a,fun i => v i.succ),v 0)=(a,v) := by
  change (a,point (v 0) (fun i : Fin n => v i.succ))=(a,v)
  exact Prod.ext rfl (Fin.cons_self_tail v)

#print axioms buildCons
#print axioms pointAnalytic
#print axioms insertAnalytic
#print axioms insertEnv
#print axioms insertId
end Spectrum.Sheets
