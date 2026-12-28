import GroupEntropy

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


theorem atomConcave {x y u v : ℝ} (p : 0≤x) (q : 0≤y) (a : 0≤u) (b : 0≤v)
    (s : u+v=1) : u*atom x + v*atom y ≤ atom (u*x+v*y) := by
  have e := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr p) (Set.mem_Ici.mpr q) a b s
  simpa only [Real.negMulLog_def,atom,smul_eq_mul,mul_neg,neg_mul] using e

theorem mixAtoms {x y z : ℝ} (p : 0≤x) (a : x≤z) (b : z≤y) :
    atom x+atom y ≤ atom z+atom (x+y-z) := by
  rcases (a.trans b).eq_or_lt with rfl|v
  · rw [a.antisymm b,add_sub_cancel_right]
  have q := p.trans (a.trans b)
  let u := (y-z)/(y-x)
  let w := (z-x)/(y-x)
  have j := sub_pos.mpr v
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr b) j.le
  have hw : 0≤w := div_nonneg (sub_nonneg.mpr a) j.le
  have s : u+w=1 := by unfold u w;field_simp;ring
  have e := atomConcave p q hu hw s
  have f := atomConcave p q hw hu ((add_comm _ _).trans s)
  rw [show u*x+w*y=z by unfold u w;field_simp;ring] at e
  rw [show w*x+u*y=x+y-z by unfold u w;field_simp;ring] at f
  linarith only [e,f,congrArg (fun a => a*atom x) s,congrArg (fun a => a*atom y) s]

theorem threeCap {q c : ℝ} (p : 3439/20000≤q) (h : q≤2/9)
    (a : 379/20000≤c) (b : c≤153/1000) :
    93/125*Real.log 2 < atom (1-q)+atom c+atom (q-c) := by
  have e := mixAtoms (by norm_num : (0:ℝ)≤379/20000) a b
  have f := mixAtoms (x:=3439/20000-c) (y:=16561/20000) (z:=q-c)
    (by linarith) (by linarith) (by linarith)
  rw [show (379:ℝ)/20000+153/1000-c=3439/20000-c by ring] at e
  rw [show 3439/20000-c+16561/20000-(q-c)=1-q by ring] at f
  have v : 93/125*Real.log 2 < atom (16561/20000)+atom (153/1000)+atom (379/20000) := threeLower
  linarith only [e,f,v]

theorem cappedTail [Fintype A] (L : Law Ω) (X : Ω → A) (x : A)
    (p : 3439/20000≤1-wt L X x) (h : 1-wt L X x≤2/9)
    (b : ∀ y, y≠x → wt L X y ≤ 153/1000) :
    93/125 < bits L X := by
  by_cases t : ∀ y, y≠x → wt L X y≤379/20000
  · exact tinyTail L X x p t
  push Not at t
  obtain ⟨y,e,a⟩ := t
  have u := threeCap p h a.le (b _ e)
  rw [sub_sub_cancel] at u
  exact (lt_div_iff₀ basePos).mpr (u.trans_le (groupThree L X e))

#print axioms atomConcave
#print axioms mixAtoms
#print axioms threeCap
#print axioms cappedTail
end Spectrum
