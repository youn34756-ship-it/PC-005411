import Branch

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def cut (l r : ℚ) (f : ℝ → ℝ) :=
  sSup {x : ℝ | ∃ q : ℚ, x=q ∧ l≤(q:ℝ) ∧ (q:ℝ)≤r ∧ 0<f l*f q}

theorem cutEq {l r : ℚ} {u : ℝ} {f : ℝ → ℝ} (m : u∈Ioo (l:ℝ) r) (z : f u=0)
    (d : StrictMonoOn f (Icc (l:ℝ) r) ∨ StrictAntiOn f (Icc (l:ℝ) r)) :
    cut l r f=u := by
  have a : (l:ℝ)∈Icc (l:ℝ) r := left_mem_Icc.mpr (m.1.trans m.2).le
  have b : u∈Icc (l:ℝ) r := Ioo_subset_Icc_self m
  have e (q : ℝ) (h : q∈Icc (l:ℝ) r) : 0<f l*f q ↔ q<u := by
    rcases d with k|k
    · have w := k a b m.1
      rw [z] at w
      rw [mul_pos_iff,← k.lt_iff_lt h b,z]
      simp [w,not_lt.mpr w.le]
    have w := k a b m.1
    rw [z] at w
    rw [mul_pos_iff_of_pos_left w,←z,k.lt_iff_gt b h]
  let S := {x : ℝ | ∃ q : ℚ, x=q ∧ l≤(q:ℝ) ∧ (q:ℝ)≤r ∧ 0<f l*f q}
  have t : u∈upperBounds S := by
    rintro _ ⟨q,rfl,h,g,w⟩
    exact ((e q ⟨h,g⟩).mp w).le
  refine le_antisymm (csSup_le (s:=S) ⟨l,l,rfl,a.1,a.2,(e l a).mpr m.1⟩ t) ?_
  apply le_of_forall_lt_imp_le_of_dense
  intro x h
  obtain ⟨q,p,j⟩ := exists_rat_btwn (max_lt h m.1)
  have v : (q:ℝ)∈Icc (l:ℝ) r := ⟨(le_max_right _ _).trans p.le,(j.trans m.2).le⟩
  exact (le_max_left _ _).trans (p.le.trans
    (le_csSup (s:=S) ⟨u,t⟩ ⟨q,rfl,v.1,v.2,(e q v).mpr j⟩))

theorem bracket {s : Set ℝ} {u : ℝ} (h : s∈𝓝 u) :
    ∃ l r : ℚ, u∈Ioo (l:ℝ) r ∧ Icc (l:ℝ) r ⊆ s := by
  obtain ⟨ε,p,t⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨l,a,b⟩ := exists_rat_btwn (sub_lt_self u p)
  obtain ⟨r,c,d⟩ := exists_rat_btwn (lt_add_of_pos_right u p)
  refine ⟨l,r,⟨b,c⟩,fun x m => t ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [m.1,m.2]

#print axioms cutEq
#print axioms bracket
end Spectrum.Sheets
