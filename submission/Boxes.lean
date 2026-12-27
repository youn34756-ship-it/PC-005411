import Entropy
noncomputable section
open Finset Filter Topology
namespace Spectrum

/-- Label each of the four variables on the same finite sample space.
Relabeling their ranges by atom numbers and padding by zeros costs nothing. -/
abbrev Index := Fin 4
abbrev Table (n : ℕ) := Fin n → Index → Fin n
abbrev Vector4 := Finset Index → ℝ
variable {n : ℕ}

def cells (X : Table n) (S : Finset Index) :=
  univ.image (fun a => fun i : S => X a i)
def mass (X : Table n) (S : Finset Index) (p : Fin n → ℝ) (y : S → Fin n) :=
  ∑ a ∈ univ.filter (fun a => (fun i : S => X a i) = y), p a
def natH (X : Table n) (S : Finset Index) (p : Fin n → ℝ) :=
  ∑ y ∈ cells X S, mass X S p y * (-Real.log (mass X S p y))
def RealizedAt (h : Vector4) (n : ℕ) : Prop :=
  ∃ (X : Table n) (p : Fin n → ℝ), (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
    ∀ S, natH X S p / Real.log 2 = h S

/-- Crossed evaluation of the power series on an interval of masses. -/
def cross (j : ℕ) (u v : ℝ) :=
  u * ∑ i ∈ range j, (max 0 (1-v))^(i+1)/((i:ℝ)+1)
def boundH (X : Table n) (S : Finset Index) (j : ℕ) (p q : Fin n → ℝ) :=
  ∑ y ∈ cells X S, cross j (mass X S p y) (mass X S q y)
def base (j : ℕ) := 2 * part j (1/2)
def err (X : Table n) (S : Finset Index) (j : ℕ) (h : Vector4) :=
  ((cells X S).card + 2*|h S|) * (1/(j:ℝ))
def Fits (h : Vector4) (X : Table n) (p q : Fin n → ℝ) (j : ℕ) : Prop :=
  ∀ S, boundH X S j p q ≤ base j * h S + err X S j h ∧
    base j * h S ≤ boundH X S j q p + err X S j h

theorem mass_mono (X : Table n) (S : Finset Index) (y : S → Fin n)
    {p q : Fin n → ℝ} (h : p ≤ q) : mass X S p y ≤ mass X S q y :=
  sum_le_sum fun a _ => h a
theorem mass_pos (X : Table n) (S : Finset Index) (y : S → Fin n)
    {p : Fin n → ℝ} (h : ∀ a, 0 ≤ p a) : 0 ≤ mass X S p y :=
  sum_nonneg fun a _ => h a

theorem bound_mono (X : Table n) (S : Finset Index) (j : ℕ)
    {p q r t : Fin n → ℝ} (hp : ∀ a, 0 ≤ p a) (h : p ≤ r) (g : t ≤ q) :
    boundH X S j p q ≤ boundH X S j r t := by
  apply sum_le_sum
  intro y _
  apply mul_le_mul (mass_mono X S y h) _ _ ((mass_pos X S y hp).trans (mass_mono X S y h))
  · apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (sub_le_sub_left (mass_mono X S y g) _)) _) (by positivity)
  · exact sum_nonneg fun i _ => by positivity

theorem error_H (X : Table n) (S : Finset Index) (j : ℕ) (hj : 0 < j)
    {p : Fin n → ℝ} (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    |boundH X S j p p - natH X S p| ≤ (cells X S).card * (1/(j:ℝ)) := by
  unfold boundH natH
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have f : ∀ y : S → Fin n, mass X S p y ≤ 1 :=
    fun _ => (sum_le_univ_sum_of_nonneg hp).trans ht.le
  calc
    _ ≤ ∑ _y ∈ cells X S, 1/(j:ℝ) := by
      apply sum_le_sum
      intro y _
      rw [cross,max_eq_right (sub_nonneg.mpr (f y))]
      exact uniform j hj _ (mass_pos X S y hp) (f y)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem error_base (j : ℕ) (hj : 0 < j) : |base j - Real.log 2| ≤ 2*(1/(j:ℝ)) := by
  have a := uniform j hj (1/2) (by norm_num) (by norm_num)
  rw [one_div (2:ℝ),Real.log_inv,neg_neg] at a
  unfold base
  rw [one_div (2:ℝ)]
  apply abs_le.mpr
  obtain ⟨l,u⟩ := abs_le.mp a
  constructor <;> linarith

theorem fits_of_exact (h : Vector4) (X : Table n)
    {p q r : Fin n → ℝ} (hp : ∀ a, 0 ≤ p a) (lo : p ≤ r) (hi : r ≤ q)
    (ht : ∑ a, r a = 1) (hh : ∀ S, natH X S r / Real.log 2 = h S)
    (j : ℕ) (hj : 0 < j) : Fits h X p q j := by
  intro S
  have hr := fun a => (hp a).trans (lo a)
  have a := abs_le.mp (error_H X S j hj hr ht)
  have b := mul_le_mul_of_nonneg_right (error_base j hj) (abs_nonneg (h S))
  rw [← abs_mul,sub_mul,mul_comm (Real.log 2),
    ← (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp (hh S)] at b
  obtain ⟨l,u⟩ := abs_le.mp b
  unfold err
  constructor
  · apply (bound_mono X S j hp lo hi).trans
    linarith
  · have k := bound_mono X S j hr hi lo
    linarith

theorem exact_of_fits (h : Vector4) (X : Table n) (p : Fin n → ℝ)
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (test : ∀ j : ℕ, 0 < j → Fits h X p p j) (S : Finset Index) :
    natH X S p / Real.log 2 = h S := by
  apply (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').2
  have zero : Tendsto (fun j : ℕ => 2 * err X S j h) atTop (𝓝 0) := by
    unfold err
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul
      (((cells X S).card:ℝ) + 2*|h S|)).const_mul 2
  have le : |natH X S p - h S * Real.log 2| ≤ 0 := by
    apply ge_of_tendsto zero
    filter_upwards [eventually_gt_atTop 0] with j hj
    have a := abs_le.mp (error_H X S j hj hp ht)
    have b := mul_le_mul_of_nonneg_right (error_base j hj) (abs_nonneg (h S))
    rw [← abs_mul,sub_mul] at b
    obtain ⟨l,u⟩ := abs_le.mp b
    obtain ⟨f,g⟩ := test j hj S
    unfold err at *
    apply abs_le.mpr
    constructor <;> linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp le)

theorem bound_limit {p q : ℕ → Fin n → ℝ} {r : Fin n → ℝ}
    (hp : Tendsto p atTop (𝓝 r)) (hq : Tendsto q atTop (𝓝 r))
    (X : Table n) (S : Finset Index) (j : ℕ) :
    Tendsto (fun m => boundH X S j (p m) (q m)) atTop (𝓝 (boundH X S j r r)) := by
  have cm : ∀ y, Continuous (fun u => mass X S u y) := by
    intro y
    unfold mass
    fun_prop
  unfold boundH cross
  apply tendsto_finsetSum
  intro y _
  have a : Tendsto (fun m => mass X S (p m) y) atTop (𝓝 (mass X S r y)) :=
    ((cm y).tendsto r).comp hp
  have b : Tendsto (fun m => mass X S (q m) y) atTop (𝓝 (mass X S r y)) :=
    ((cm y).tendsto r).comp hq
  apply a.mul
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_const_nhds.max (tendsto_const_nhds.sub b)).pow _).div_const _
end Spectrum
#print axioms Spectrum.fits_of_exact
#print axioms Spectrum.exact_of_fits
