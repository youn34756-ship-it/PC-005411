import Pattern

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Finset
variable {n : ℕ}
abbrev Express {n : ℕ} (x : Pair n) := CodeAt (params inputs) x

theorem rowCode (P : Pattern n) (x : Pair n) (i : Fin n) :
    Express x (fun z => row P z.2 i) := by
  unfold row
  by_cases e : i∈P.rows
  · simp only [e,↓reduceIte];exact pslot x _
  simp only [e,↓reduceIte];simpa using rat (params inputs) x 0

theorem colCode (P : Pattern n) (x : Pair n) (i : Fin n) :
    Express x (fun z => col P z.2 i) := by
  unfold col
  by_cases e : i∈P.cols
  · simp only [e,↓reduceIte];exact pslot x _
  simp only [e,↓reduceIte];simpa using rat (params inputs) x 0

theorem localLive {P : Pattern n} {x : Pair n} (h : live P x.2) :
    ∀ᶠ y in 𝓝 x, live P y.2 := by
  unfold live
  refine Eventually.and (eventually_all.mpr ?_) (eventually_all.mpr ?_)
  · intro i
    by_cases m : i∈P.rows
    · exact ((rowCode P x i).1.continuousAt.eventually (lt_mem_nhds (h.1 i m))).mono
        fun _ y _ => y
    exact Eventually.of_forall fun _ b => (m b).elim
  intro i
  by_cases m : i∈P.cols
  · exact ((colCode P x i).1.continuousAt.eventually (lt_mem_nhds (h.2 i m))).mono
      fun _ y _ => y
  exact Eventually.of_forall fun _ b => (m b).elim

theorem rawCode (P : Pattern n) (x : Pair n) (h : live P x.2) (S : Finset Index) :
    Express x (fun z => raw P z.2 S) := by
  have a (i : Cell n) : Express x (fun z => area P z.2 i) :=
    times (rowCode P x i.1) (colCode P x i.2)
  refine series (active P) (fun i (z : Pair n) =>
    area P z.2 i * (0-Real.log (∑ j ∈ fiber P S i, area P z.2 j))) ?_
  intro i m
  have y := series (fiber P S i) (fun j (z : Pair n) => area P z.2 j) (fun j _ => a j)
  have b : Express x (fun _ => 0) := by simpa using rat (params inputs) x 0
  exact times (a i) (minus b (logTerm y (positiveBlock h S i m)))

theorem targetCode (x : Pair n) (S : Finset Index) :
    Express x (fun z => target z.1 S) := by
  simp only [target,coords]
  split_ifs
  · simpa using rat (params inputs) x 0
  · simpa using rat (params inputs) x (1/2)
  · exact xslot x _
  · exact xslot x _
  · exact xslot x _
  simpa using rat (params inputs) x 1

theorem residualCode (P : Pattern n) (x : Pair n) (h : live P x.2) :
    Express x (fun z => err P z.1 z.2) := by
  have sqc {f : Pair n → ℝ} (v : Express x f) : Express x (fun z => sq (f z)) := times v v
  have j : Express x (fun _ => 1) := by simpa using rat (params inputs) x 1
  have k : Express x (fun _ => Real.log 2) :=
    logTerm (by simpa using rat (params inputs) x 2) (by norm_num)
  have r := series univ (fun i (z : Pair n) => row P z.2 i) (fun i _ => rowCode P x i)
  have c := series univ (fun i (z : Pair n) => col P z.2 i) (fun i _ => colCode P x i)
  unfold err
  refine plus (plus (sqc (minus r j)) (sqc (minus c j))) ?_
  exact series univ (fun S (z : Pair n) => sq (raw P z.2 S - target z.1 S * Real.log 2))
    (fun S _ => sqc (minus (rawCode P x h S) (times (targetCode x S) k)))

#print axioms rowCode
#print axioms colCode
#print axioms localLive
#print axioms rawCode
#print axioms targetCode
#print axioms residualCode
end Spectrum.Sheets
