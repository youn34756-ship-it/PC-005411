import Vertical

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem implicitRoot {F : E × ℝ → ℝ} {a : E} {u : ℝ} (h : AnalyticAt ℝ F (a,u))
    (z : F (a,u)=0) (k : vert F (a,u)≠0) :
    ∃ g : E → ℝ, AnalyticAt ℝ g a ∧ g a=u ∧ ∀ᶠ x in 𝓝 a, F (x,g x)=0 := by
  rw [vertical h] at k
  let T := fun p : E × ℝ => (p.1,F p)
  let i := triInv _ k
  have ht : AnalyticAt ℝ T (a,u) := analyticAt_fst.prod h
  have d : HasStrictFDerivAt T i.toContinuousLinearMap (a,u) :=
    hasStrictFDerivAt_fst.prodMk h.hasStrictFDerivAt
  let R := d.toOpenPartialHomeomorph _
  have m : (a,u)∈R.source := d.mem_toOpenPartialHomeomorph_source
  obtain ⟨P,H⟩ := ht
  have H' : HasFPowerSeriesAt R P (a,u) := H
  have j := R.hasFPowerSeriesAt_symm m H' (i:=i) (by
    apply (continuousMultilinearCurryFin1 ℝ (E × ℝ) (E × ℝ)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact H.hasFDerivAt.unique d.hasFDerivAt)
  have ac : AnalyticAt ℝ R.symm (a,0) := by
    rw [←z];exact j.analyticAt
  let w := fun x : E => R.symm (x,0)
  have wc : AnalyticAt ℝ w a := ac.comp (f:=fun x : E => (x,(0:ℝ))) (analyticAt_id.prod analyticAt_const)
  refine ⟨fun x => (w x).2,analyticAt_snd.comp wc,?_,?_⟩
  · unfold w;rw [←z];exact congrArg Prod.snd (R.left_inv m)
  have ma : (a,0)∈R.target := by rw [←z];exact R.map_source m
  have cc : Continuous (fun x : E => (x,(0:ℝ))) := by fun_prop
  filter_upwards [cc.continuousAt (x:=a) (R.open_target.mem_nhds ma)] with x hx
  have b : ((w x).1,F (w x))=(x,0) := R.right_inv hx
  obtain ⟨p,q⟩ := Prod.mk.inj b
  exact (congrArg (fun y => F (y,(w x).2)) p.symm).trans q

#print axioms implicitRoot
end Spectrum.Sheets
