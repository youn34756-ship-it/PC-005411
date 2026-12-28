import ProductLaw

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


theorem binaryBits (L : Law Ω) (X : Ω → Bool) :
    bits L X = Real.binEntropy (wt L X true) / Real.log 2 := by
  have a := wtPush L X (fun x => -Real.log (wt L X x))
  rw [Fintype.sum_bool] at a
  have b := wtSum L X
  rw [Fintype.sum_bool] at b
  rw [bits,hnat,←a,show wt L X false=1-wt L X true by linarith,Real.binEntropy,
    Real.log_inv,Real.log_inv]

theorem constantBits (L : Law Ω) (X : Ω → A) (p : ∀ u v, X u=X v) :
    bits L X=0 := by
  have t (v : Ω) : wt L X (X v)=1 := by
    unfold wt
    rw [filter_true_of_mem (fun u _ => p u v),L.total]
  simp [bits,hnat,t]

theorem binaryRealization {t : ℝ} (h : 0≤t) (k : t≤1) :
    ∃ L : Law Bool, bits L id=t := by
  have v : t*Real.log 2 ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy 2⁻¹) := by
    rw [Real.binEntropy_zero,Real.binEntropy_two_inv]
    exact ⟨mul_nonneg h basePos.le,mul_le_of_le_one_left basePos.le k⟩
  obtain ⟨p,a,b⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤2⁻¹)
    Real.binEntropy_continuous.continuousOn v
  let L : Law Bool :=
    ⟨fun w => if w then p else 1-p,
      fun w => by split;exact a.1;linarith [a.2], by rw [Fintype.sum_bool];simp⟩
  refine ⟨L,?_⟩
  rw [binaryBits,show wt L id true=p by simp [wt,L,sum_filter],
    b,mul_div_cancel_right₀ _ basePos.ne']

def carry (S : Finset Index) (t : ℝ) : Vector4 := fun T => if Disjoint T S then 0 else t

theorem carryBits (S : Finset Index) {t : ℝ} (h : 0≤t) (k : t≤1) :
    RealizedAt (carry S t) 2 := by
  obtain ⟨L,e⟩ := binaryRealization h k
  let X := fun w : Bool => fun i => if i∈S then w else false
  have a : vectorOf L X=carry S t := by
    funext T
    rw [vectorOf,carry]
    split
    · next v =>
      apply constantBits
      intro u w
      apply (tupleEq _ _ _ _).mpr
      intro i hi
      simp [X,disjoint_left.mp v hi]
    · next v =>
      rw [←e]
      apply bitsSame
      intro u w
      constructor
      · intro b
        obtain ⟨i,hi,ii⟩ := not_disjoint_iff.mp v
        simpa [X,ii] using (tupleEq _ _ _ _).mp b i hi
      · intro b;rw [show u=w from b]
  rw [←a,←Fintype.card_bool]
  exact realizedVector _ _

#print axioms binaryBits
#print axioms constantBits
#print axioms binaryRealization
#print axioms carryBits
end Spectrum
