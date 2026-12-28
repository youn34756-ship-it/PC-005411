import Dilution

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

open Filter Topology

variable {h g : Vector4} {t : ℝ}

theorem entropicAdd (a : h∈entropic) (b : g∈entropic) : h+g∈entropic := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := b
  exact ⟨_,combineRealizations u v⟩

theorem emptyZero {Ω A : Type} [Fintype Ω] (L : Law Ω) (X : Ω → Index → A) :
    vectorOf L X ∅=0 :=
  constantBits L _ (by intro u v;simp [tupleEq])

theorem repeatEntropic (a : h∈entropic) (n : ℕ) (p : 0<n) :
    (fun S => (n:ℝ)*h S)∈entropic := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · simpa [e] using a
    have v := entropicAdd (ih (by omega)) a
    convert v using 1
    funext S
    simp [add_mul]

def diluteVector (h : Vector4) (t : ℝ) (n : ℕ) : Vector4 := fun S =>
  if S=∅ then 0 else Real.binEntropy (t/n) / Real.log 2 + t*h S

theorem dilutionRealized (v : h∈entropic) (p : 0≤t) (n : ℕ) (u : 0<n) (e : t≤n) :
    diluteVector h t n ∈ entropic := by
  obtain ⟨m,j⟩ := repeatEntropic v n u
  obtain ⟨L,X,k⟩ := lawOfRealized j
  have d : 0<(n:ℝ) := by exact_mod_cast u
  have a : 0≤t/n := by positivity
  have b : t/n≤1 := (div_le_one d).mpr e
  have w : diluteVector h t n=vectorOf (dilute L a b) (gated X) := by
    funext S
    rw [diluteVector]
    split
    · next r => rw [r,emptyZero]
    · next r =>
      rw [gatedBits L X a b (nonempty_iff_ne_empty.mpr r),k]
      simp only [←mul_assoc,div_mul_cancel₀ _ d.ne']
  rw [w]
  exact ⟨_,realizedVector _ _⟩

theorem dilutionLimit (v : h∈entropic) (t : ℝ) :
    Tendsto (diluteVector h t) atTop (𝓝 (fun S => t*h S)) := by
  obtain ⟨n,j⟩ := v
  obtain ⟨L,X,rfl⟩ := lawOfRealized j
  apply tendsto_pi_nhds.mpr
  intro S
  by_cases p : S=∅
  · simp [diluteVector,p,emptyZero]
  have q := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop t
  have e := ((Real.binEntropy_continuous.continuousAt.tendsto.comp q).div_const
    (Real.log 2)).add_const (t*vectorOf L X S)
  simpa [diluteVector,p,Function.comp_def] using e

theorem coneAdd (a : h∈entropic) (b : g∈entropic) {s : ℝ} (p : 0≤s) (q : 0≤t) :
    (fun S => s*h S + t*g S) ∈ closure entropic := by
  apply mem_closure_of_tendsto ((dilutionLimit a s).add (dilutionLimit b t))
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n u v w
  exact entropicAdd (dilutionRealized a p n u v) (dilutionRealized b q n u w)

#print axioms entropicAdd
#print axioms emptyZero
#print axioms repeatEntropic
#print axioms dilutionRealized
#print axioms dilutionLimit
#print axioms coneAdd
end Spectrum
