import EdgeEquality

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def rootsP (d : ℝ) := Set.Icc (0:ℝ) (1/2) ∩ {p | lossP p=2*d}
def tune (d : ℝ) := sInf (rootsP d)

theorem fullLoss : lossP (1/2) = 2 := by
  have a : coin (1/2)=1 := by
    rw [coin,one_div,Real.binEntropy_two_inv,div_self basePos.ne']
  rw [lossP,show (2:ℝ)*(1/2)*(1-1/2)=1/2 by norm_num,a]
  norm_num

theorem tuneSpec {d : ℝ} (p : 0≤d) (q : d≤1) :
    tune d ∈ Set.Icc (0:ℝ) (1/2) ∧ lossP (tune d)=2*d := by
  have a : IsCompact (rootsP d) :=
    isCompact_Icc.inter_right (isClosed_eq lossContinuous continuous_const)
  apply a.sInf_mem
  obtain ⟨w,r,s⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/2)
    lossContinuous.continuousOn (show 2*d∈Set.Icc (lossP 0) (lossP (1/2)) by
      rw [fullLoss,show lossP 0=0 by simp [lossP,coin]]
      exact ⟨by linarith,by linarith⟩)
  exact ⟨w,r,s⟩

theorem tuneZero : tune 0=0 := by
  refine le_antisymm ?_ (tuneSpec le_rfl (by norm_num)).1.1
  have e : (0:ℝ)∈rootsP 0 := ⟨⟨le_rfl,by norm_num⟩,by simp [lossP,coin]⟩
  exact csInf_le ⟨0,fun _ h => h.1.1⟩ e

def bar (p : ℝ) (k : Index) : Vector4 :=
  if h : 0≤p ∧ p≤1 then
    vectorOf (pairLaw h.1 h.2) (col (if k=2 then parityBit else fixedBit)
      (if k=2 then fixedBit else parityBit))
  else 0

theorem barLaw {p : ℝ} (a : 0≤p) (b : p≤1) (k : Index) : bar p k∈entropic := by
  rw [bar,dite_eq_left ⟨a,b⟩];exact ⟨_,realizedVector _ _⟩

theorem barZero (k : Index) : bar 0 k=0 := by
  rw [bar,dite_eq_left ⟨le_rfl,by norm_num⟩]
  have e := squareBits (p:=0) le_rfl (by norm_num)
  simp [coin] at e
  funext S
  rw [vectorOf]
  apply le_antisymm
  · exact (bitOrder (X:=id) _ (fun u v h => congrArg _ (show u=v from h))).1.trans e.le
  apply le_trans (constantBits (pairLaw (p:=0) le_rfl (by norm_num)) (fun _ => ()) (by intros;rfl)).ge
  exact (bitOrder _ (fun _ _ _ => rfl)).1

#print axioms fullLoss
#print axioms tuneSpec
#print axioms tuneZero
#print axioms barLaw
#print axioms barZero
end Spectrum
