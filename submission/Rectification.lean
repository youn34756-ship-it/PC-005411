import ParityCorrection

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def imbalance (v : Vector4) := |interaction v 2-interaction v 3|
def benefit (v : Vector4) := (lost v-interaction v 2-interaction v 3)/2
def correct (v : Vector4) :=
  v + bar (tune (imbalance v)) (if interaction v 2≤ interaction v 3 then 2 else 3)

theorem tightAdd {v w : Vector4} (a : tightTable v) (b : tightTable w) :
    tightTable (v+w) := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := b
  simp only [tightTable,Pi.add_apply,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem corrected {v : Vector4} (a : imbalance v≤1) (b : 0≤benefit v) :
    lost (correct v)=lost v+imbalance v ∧ surplus (correct v)=benefit v ∧
      balanced (correct v) := by
  obtain ⟨⟨p,q⟩,t⟩ := tuneSpec (show 0≤ imbalance v from abs_nonneg _) a
  let i : Index := if interaction v 2≤ interaction v 3 then 2 else 3
  let w := bar (tune (imbalance v)) i
  have u : lost (correct v)=lost v+lost w := by
    change lost (v+w)=_
    simp only [lost,Pi.add_apply];ring
  have j (k) : interaction (correct v) k=interaction v k+interaction w k := by
    change interaction (v+w) k=_
    simp only [interaction,Pi.add_apply];ring
  obtain ⟨c,d,e⟩ := barMetrics p (by linarith) i
  unfold balanced surplus
  unfold w at u j
  rw [u,j,j,c,d,e,t]
  unfold i imbalance benefit at *
  by_cases h : interaction v 2≤ interaction v 3
  · rw [ite_eq_left h,ite_eq_left rfl,ite_eq_left rfl,abs_of_nonpos (sub_nonpos.mpr h)]
    exact ⟨by ring,by ring,by linarith,by linarith⟩
  rw [ite_eq_right h,ite_eq_right (by decide),ite_eq_right (by decide),
    abs_of_nonneg (by linarith)]
  exact ⟨by ring,by ring,by linarith,by linarith⟩

theorem correctId {v : Vector4} (b : balanced v) :
    correct v=v ∧ lost v+imbalance v=lost v ∧ benefit v=surplus v ∧ imbalance v≤1 := by
  have u : imbalance v=0 := by simp [imbalance,b.1]
  rw [correct,u,tuneZero,barZero,add_zero,add_zero,benefit,surplus,b.1]
  exact ⟨rfl,rfl,by ring,by norm_num⟩

#print axioms tightAdd
#print axioms corrected
#print axioms correctId
end Spectrum
