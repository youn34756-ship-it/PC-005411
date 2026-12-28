import ChartBase

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def vert (F : E × ℝ → ℝ) (p : E × ℝ) := deriv (fun z => F (p.1,z)) p.2

omit [CompleteSpace E] in
theorem vertical {F : E × ℝ → ℝ} {p : E × ℝ} (h : AnalyticAt ℝ F p) :
    vert F p=fderiv ℝ F p (0,1) := by
  exact (h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

omit [CompleteSpace E] in
theorem verticalAnalytic {F : E × ℝ → ℝ} {p : E × ℝ} (h : AnalyticAt ℝ F p) :
    AnalyticAt ℝ (vert F) p := by
  have a : AnalyticAt ℝ (fun z => fderiv ℝ F z (0,1)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : E × ℝ)).analyticAt _).comp h.fderiv
  exact a.congr (h.eventually_analyticAt.mono fun _ b => (vertical b).symm)

def tri (l : E × ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.fst ℝ E ℝ).prod l

omit [CompleteSpace E] in
theorem triEq (l : E × ℝ →L[ℝ] ℝ) (x : E) (y : ℝ) :
    l (x,y)=l (x,0)+y*l (0,1) := by
  rw [←smul_eq_mul,←map_smul,←map_add];simp

def triInv (l : E × ℝ →L[ℝ] ℝ) (k : l (0,1)≠0) : (E × ℝ) ≃L[ℝ] E × ℝ :=
  ContinuousLinearEquiv.ofBijective (tri l) (by
    rw [LinearMap.ker_eq_bot]
    rintro ⟨x,y⟩ ⟨a,b⟩ e
    change (x,l (x,y))=(a,l (a,b)) at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    rw [triEq,triEq l x b] at h
    rw [mul_right_cancel₀ k (add_left_cancel h)]) (by
    rw [LinearMap.range_eq_top]
    rintro ⟨x,y⟩
    refine ⟨(x,(y-l (x,0))/l (0,1)),Prod.ext rfl ?_⟩
    change l (x,(y-l (x,0))/l (0,1))=y
    rw [triEq,div_mul_cancel₀ _ k,add_sub_cancel])

#print axioms vertical
#print axioms verticalAnalytic
#print axioms triEq
end Spectrum.Sheets
