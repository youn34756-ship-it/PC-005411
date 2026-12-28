import LogCertificates

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω]


theorem binaryChord {u : ℝ} (p : 0≤u) (q : u≤1/9) :
    9/2*u*Real.log 2 ≤ Real.binEntropy u := by
  have w := Real.strictConcave_binEntropy.concaveOn.2
    (show (1:ℝ)/9∈Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (0:ℝ)∈Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (by linarith : 0≤9*u) (by linarith : 0≤1-9*u) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Real.binEntropy_zero,
    show 9*u*(1/9)+(1-9*u)*0=u by ring] at w
  linarith only [w,mul_le_mul_of_nonneg_left binaryNinth.le p]

theorem heavyExists (L : Law Ω) (X : Ω → A) (h : bits L X<1) :
    ∃ i, 1/2<wt L X i := by
  by_contra! a
  have v : ∑ w, L.p w * Real.log 2 ≤ hnat L X := by
    apply sum_le_sum
    intro w _
    rcases (L.nonneg w).eq_or_lt with p|p
    · simp [←p]
    apply mul_le_mul_of_nonneg_left _ p.le
    have t := Real.log_le_log (p.trans_le (wtSelf L X w)) (a (X w))
    rw [one_div,Real.log_inv] at t
    linarith
  rw [←sum_mul,L.total,one_mul] at v
  exact h.not_ge ((le_div_iff₀ basePos).mpr (by simpa using v))

def diffAtom (i : A) (x : A) : Bool := decide (x≠i)

theorem complementMass (L : Law Ω) (X : Ω → A) (i : A) :
    wt L (diffAtom i ∘ X) true=1-wt L X i := by
  have e := wtSum L (diffAtom i ∘ X)
  have q : wt L (diffAtom i ∘ X) false=wt L X i := by
    unfold wt
    apply sum_congr _ (fun _ _ => rfl)
    ext v
    simp [diffAtom]
  rw [Fintype.sum_bool,q] at e
  linarith

theorem atomEntropy (L : Law Ω) (X : Ω → A) (i : A) :
    Real.binEntropy (1-wt L X i) ≤ hnat L X := by
  have w := (bitOrder (X:=X) (Y:=diffAtom i ∘ X) L
    (fun _ _ e => congrArg (diffAtom i) e)).1
  rw [binaryBits,complementMass,bits] at w
  exact (div_le_div_iff_of_pos_right basePos).mp w

def Heavy (L : Law Ω) (X : Ω → A) (i : A) := 0<1-wt L X i ∧ 1-wt L X i<1/9

theorem halfHeavy (L : Law Ω) (X : Ω → A) (h : bits L X=1/2) : ∃ i, Heavy L X i := by
  obtain ⟨i,p⟩ := heavyExists L X (by linarith)
  have t := (div_eq_iff basePos.ne').mp h
  refine ⟨i,?_,?_⟩
  · by_contra! a
    have b : wt L X i=1 := by linarith [wtMax L X i]
    have c : hnat L X=0 := by
      apply sum_eq_zero
      intro w _
      rcases (L.nonneg w).eq_or_lt with q|q
      · simp [←q]
      have e : X w=i := by
        by_contra r
        have j := wtSelf L (diffAtom i ∘ X) w
        rw [show (diffAtom i ∘ X) w=true by simp [diffAtom,r],complementMass,b] at j;linarith
      simp [e,b]
    linarith [basePos]
  · by_contra! a
    have u := Real.binEntropy_strictMonoOn.monotoneOn
      (show (1:ℝ)/9∈Set.Icc 0 2⁻¹ by constructor <;> norm_num)
      (show 1-wt L X i∈Set.Icc 0 2⁻¹ by constructor <;> linarith) a
    linarith [atomEntropy L X i,binaryNinth]

#print axioms binaryChord
#print axioms heavyExists
#print axioms complementMass
#print axioms atomEntropy
#print axioms halfHeavy
end Spectrum
