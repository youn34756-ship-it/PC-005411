import GridEntropy

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

def lost (v : Vector4) := v {0}+v {1}-v {2,3}

def interaction (v : Vector4) (i : Index) :=
  v {0,i}+v {1,i}-v {0}-v {1}-v {i}

def surplus (v : Vector4) := lost v/2-interaction v 2

def floorK (v : Vector4) := max
  (v {1,2}+v {1,3}-v {0}-2*v {1})
  (v {0,2}+v {0,3}-2*v {0}-v {1})

def ceilK (v : Vector4) :=
  1/2 - 2*(v {0}+v {1} - min (min (v {0,2}) (v {0,3})) (min (v {1,2}) (v {1,3})))

def balanced (v : Vector4) :=
  interaction v 2 = interaction v 3 ∧ 0≤surplus v

def strand (v : Vector4) (k : ℝ) := prism (lost v) (surplus v) k

def padding (v : Vector4) (k : ℝ) :=
  (carry {0,2,3} (k-(v {1,2}+v {1,3}-v {0}-2*v {1})) +
   carry {1,2,3} (k-(v {0,2}+v {0,3}-2*v {0}-v {1}))) +
  ((carry {0,2} (1/4-k/2-(v {0}+v {1}-v {1,3})) +
    carry {1,2} (1/4-k/2-(v {0}+v {1}-v {0,3}))) +
   (carry {0,3} (1/4-k/2-(v {0}+v {1}-v {1,2})) +
    carry {1,3} (1/4-k/2-(v {0}+v {1}-v {0,2}))))

theorem carryAny (S : Finset Index) {t : ℝ} (p : 0≤t) : carry S t∈entropic := by
  obtain ⟨n,e⟩ := exists_nat_gt t
  have v := p.trans_lt e
  have w := repeatEntropic (show carry S (t/n)∈entropic from
    ⟨2,carryBits _ (by positivity) ((div_le_one v).mpr e.le)⟩) n (by exact_mod_cast v)
  convert w using 1
  funext T
  unfold carry
  split
  · simp
  exact (mul_div_cancel₀ _ v.ne').symm

theorem paddingEntropic {v : Vector4} {k : ℝ} (a : floorK v≤k) (b : k≤ceilK v) :
    padding v k ∈ entropic := by
  obtain ⟨p,q⟩ := max_le_iff.mp a
  unfold ceilK at b
  have e : v {0}+v {1}-(1/4-k/2) ≤
      min (min (v {0,2}) (v {0,3})) (min (v {1,2}) (v {1,3})) := by linarith
  simp only [le_min_iff] at e
  unfold padding
  refine entropicAdd (entropicAdd (carryAny _ ?_) (carryAny _ ?_))
    (entropicAdd (entropicAdd (carryAny _ ?_) (carryAny _ ?_))
      (entropicAdd (carryAny _ ?_) (carryAny _ ?_)))
  all_goals linarith

#print axioms carryAny
#print axioms paddingEntropic
end Spectrum
