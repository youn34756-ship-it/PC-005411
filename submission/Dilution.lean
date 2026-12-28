import ForbiddenRegion

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


variable {r : ℝ}

def dilute (L : Law Ω) (p : 0≤r) (q : r≤1) : Law (Option Ω) where
  p := fun w => match w with
    | none => 1-r
    | some u => r*L.p u
  nonneg := by
    rintro (_|x)
    · exact sub_nonneg.mpr q
    exact mul_nonneg p (L.nonneg x)
  total := by rw [Fintype.sum_option];simp only [←mul_sum,L.total,mul_one,sub_add_cancel]

theorem diluteNone (L : Law Ω) (X : Ω → A) (p : 0≤r) (q : r≤1) :
    wt (dilute L p q) (Option.map X) none=1-r := by
  rw [wt,sum_filter,Fintype.sum_option]
  simp [dilute]

theorem diluteSome (L : Law Ω) (X : Ω → A) (p : 0≤r) (q : r≤1) (x : A) :
    wt (dilute L p q) (Option.map X) (some x)=r*wt L X x := by
  rw [wt,sum_filter,Fintype.sum_option,wt,sum_filter,mul_sum]
  simp [dilute,mul_ite]

theorem diluteBits (L : Law Ω) (X : Ω → A) (p : 0≤r) (q : r≤1) :
    bits (dilute L p q) (Option.map X) = Real.binEntropy r / Real.log 2 + r*bits L X := by
  have a (u : Ω) : r*L.p u*(-Real.log (r*wt L X (X u))) =
      L.p u*(r*(-Real.log r)) + r*(L.p u*(-Real.log (wt L X (X u)))) := by
    rcases p.eq_or_lt with e|e
    · rw [←e];simp
    rcases (L.nonneg u).eq_or_lt with h|h
    · rw [←h];simp
    rw [Real.log_mul e.ne' (h.trans_le (wtSelf L X u)).ne']
    ring
  rw [bits,bits,←mul_div_assoc,←add_div,hnat,Fintype.sum_option]
  change ((1-r)*(-Real.log (wt (dilute L p q) (Option.map X) none)) +
    ∑ u, r*L.p u*(-Real.log (wt (dilute L p q) (Option.map X) (some (X u)))))/_=_
  simp_rw [diluteNone,diluteSome,a,sum_add_distrib,←sum_mul,←mul_sum,L.total,one_mul]
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,hnat]
  ring

def gated (X : Ω → Index → A) (w : Option Ω) (i : Index) :=
  w.map (fun u => X u i)

theorem gatedBits (L : Law Ω) (X : Ω → Index → A) (p : 0≤r) (q : r≤1)
    {S : Finset Index} (t : S.Nonempty) :
    vectorOf (dilute L p q) (gated X) S =
      Real.binEntropy r / Real.log 2 + r*vectorOf L X S := by
  rw [vectorOf,vectorOf,←diluteBits L _ p q]
  apply bitsSame
  obtain ⟨i,a⟩ := t
  rintro (_|u) (_|v)
  · simp
  · simp [tupleEq,gated,not_forall]
    exact ⟨i,a⟩
  · simp [tupleEq,gated,not_forall]
    exact ⟨i,a⟩
  · simp [tupleEq,gated]

#print axioms diluteNone
#print axioms diluteSome
#print axioms diluteBits
#print axioms gatedBits
end Spectrum
