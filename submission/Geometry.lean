import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Finset
noncomputable section
namespace Spectrum


theorem input (x u v : ℝ) (h : u+v=1) (he : u=v)
    (hl : u+v-x=0) : u=1/2 ∧ v=1/2 ∧ x=1 := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem boundX (x y z : ℝ) (ing : 4*z-3-2*x+y≤0)
    (sh : 1-y≤z-x) : x≤(3*y-1)/2 := by linarith

theorem face (x z : ℝ) (ing : 4*z-3-2*x+1≤0)
    (sh : 0≤2*z-1-x) (ind : 1≤2*x) (top : x≤1) :
    z=(x+1)/2 ∧ 1/2≤x ∧ x≤1 := by
  exact ⟨by linarith,by linarith,top⟩

theorem shared (x : ℝ) (h : 1/2≤x) (k : x≤1) :
    0≤x-1/2 ∧ 0≤(1-x)/2 ∧ (x-1/2)+2*((1-x)/2)=1/2 ∧
    2*((x-1/2)+(1-x)/2)=x ∧ 1/2+(x-1/2)+(1-x)/2=(x+1)/2 := by
  refine ⟨by linarith,by linarith,?_⟩
  exact ⟨by ring,by ring,by ring⟩

theorem flag (a b q : ℝ) (h : a*(1-b)+b*(1-a)≤q) :
    (a+b)-(a+b)^2/2 ≤ q := by nlinarith [sq_nonneg (a-b)]

theorem tail_lower (a b u v w : ℝ) (ha : a≤1/9) (hb : b≤1/9)
    (hu : 0≤u) (hv : 0≤v) (h : a+b≤w) (pa : 0≤a) (pb : 0≤b) :
    (1-min w (1/9))*(u+v) ≤ (1-b)*u+(1-a)*v := by
  have ma : a ≤ min w (1/9) := le_min (by linarith) ha
  have mb : b ≤ min w (1/9) := le_min (by linarith) hb
  nlinarith

theorem derivative (p q t E : ℝ) (hq : p≤q) (ht : t≤1)
    (he : 0≤E) (h : 0≤q) (k : ℝ) (hk : k≤t) :
    (1-t)*p - (1-k)*q - E ≤ 0 := by nlinarith

theorem large_tail (t q : ℝ) (ha : 19/100 ≤ t) (hb : t≤2/9)
    (hq : t-t^2/2≤q) : 3439/20000≤q := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2-t-19/100 by linarith)]

theorem projection (x y z : ℝ) (hi : 4*z-3-2*x+y≤0)
    (hs : 1-y≤z-x) (hy : y≤37/50) : x≤61/100 := by linarith

theorem head (q : ℝ) (hq : 3439/20000≤q) (h : q≤2/9) :
    1-q ≤ 1-3439/20000 ∧ 1-q+19/125 ≤ 1-3439/20000+19/125 ∧
    0<q-19/125 ∧ q-19/125≤19/125 :=
  ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem excluded (t : ℝ) (h : 1/2+t/2 > 37/50) : 12/25<t := by linarith

#print axioms input
#print axioms boundX
#print axioms face
#print axioms shared
#print axioms flag
#print axioms tail_lower
#print axioms derivative
#print axioms large_tail
#print axioms projection
#print axioms head
#print axioms excluded
end Spectrum
