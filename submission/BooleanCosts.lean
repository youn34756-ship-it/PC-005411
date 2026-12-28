import BiasedSquare

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {p : ℝ} (a : 0≤p) (b : p≤1)


theorem atomMul (u v : ℝ) : atom (u*v)=v*atom u+u*atom v := by
  simpa [atom,Real.negMulLog_def] using Real.negMulLog_mul u v

theorem atomNone : atom 0=0 := by simp [atom]

theorem splitCoin (p : ℝ) : coin p = (atom p + atom (1-p))/Real.log 2 := by
  rw [coin,Real.binEntropy,Real.log_inv,Real.log_inv];rfl

theorem andOrCost :
    bits (pairLaw a b) (joinVar bothOn oneOn) = 2*coin p - 2*p*(1-p) := by
  rw [jointCost,splitCoin]
  simp [wt,sum_filter,Fintype.sum_prod_type,pairLaw,productLaw,bern,
    bothOn,oneOn,joinVar]
  rw [show p*(1-p)+(1-p)*p=2*(p*(1-p)) by ring]
  simp only [atomMul,atomNone,show atom 2=2*(-Real.log 2) from rfl]
  have h := basePos
  field_simp
  ring

theorem andOrMixed :
    bits (pairLaw a b) (joinVar Prod.fst bothOn) +
    bits (pairLaw a b) (joinVar Prod.fst oneOn) = 3*coin p := by
  rw [jointCost,jointCost,splitCoin]
  simp [wt,sum_filter,Fintype.sum_prod_type,pairLaw,productLaw,bern,
    bothOn,oneOn,joinVar]
  rw [show (1-p)*p+(1-p)*(1-p)=1-p by ring,show p*p+p*(1-p)=p by ring]
  simp only [atomMul,atomNone]
  ring

theorem andOrOther :
    bits (pairLaw a b) (joinVar Prod.snd bothOn) +
    bits (pairLaw a b) (joinVar Prod.snd oneOn) = 3*coin p := by
  rw [jointCost,jointCost,splitCoin]
  simp [wt,sum_filter,Fintype.sum_prod_type,pairLaw,productLaw,bern,
    bothOn,oneOn,joinVar]
  rw [mul_comm (1-p) p]
  rw [show p*(1-p)+(1-p)*(1-p)=1-p by ring,show p*p+p*(1-p)=p by ring]
  simp only [atomMul,atomNone]
  ring

#print axioms atomMul
#print axioms atomNone
#print axioms splitCoin
#print axioms andOrCost
#print axioms andOrMixed
#print axioms andOrOther
end Spectrum
