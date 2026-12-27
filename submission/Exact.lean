import Boxes
noncomputable section
open Finset Filter Topology
namespace Spectrum

variable {n : ℕ}

def lower (m : ℕ) (b : Fin n → Fin (m+1)) : Fin n → ℝ :=
  fun a => ((b a).val:ℝ) / m
def upper (m : ℕ) (b : Fin n → Fin (m+1)) : Fin n → ℝ :=
  fun a => lower m b a + 1/(m:ℝ)

def Level (h : Vector4) (X : Table n) (m : ℕ) : Prop :=
  ∃ b : Fin n → Fin (m+1), (∑ a, lower m b a) ≤ 1 ∧ 1 ≤ (∑ a, upper m b a) ∧
    ∀ j : ℕ, 0 < j → j ≤ m → Fits h X (lower m b) (upper m b) j

theorem grid_needed (h : Vector4) (hr : RealizedAt h n) :
    ∃ X : Table n, ∀ m : ℕ, 0 < m → Level h X m := by
  obtain ⟨X,p,hp,ht,e⟩ := hr
  refine ⟨X,?_⟩
  intro m hm
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have f (a : Fin n) : ⌊p a*m⌋₊ ≤ m := by
    have hu : p a ≤ 1 := (single_le_sum (f:=p) (fun i _ => hp i) (mem_univ a)).trans ht.le
    have z : (⌊p a*m⌋₊:ℝ) ≤ (m:ℝ) :=
      (Nat.floor_le (mul_nonneg (hp a) pos.le)).trans (mul_le_of_le_one_left pos.le hu)
    exact_mod_cast z
  let b := fun a => (⟨⌊p a*m⌋₊,Nat.lt_succ_of_le (f a)⟩ : Fin (m+1))
  have lo : lower m b ≤ p := fun a =>
    (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg (hp a) pos.le))
  have hi : p ≤ upper m b := by
    intro a
    unfold upper lower
    rw [← add_div]
    exact (le_div_iff₀ pos).mpr (Nat.lt_floor_add_one _).le
  have hn : ∀ a, 0 ≤ lower m b a := by intro a; unfold lower; positivity
  exact ⟨b,(sum_le_sum (fun a _ => lo a)).trans ht.le,
    ht.ge.trans (sum_le_sum (fun a _ => hi a)),fun j hj _ => fits_of_exact h X hn lo hi ht e j hj⟩

theorem grid_sufficient (h : Vector4) (X : Table n) (test : ∀ m : ℕ, 0 < m → Level h X m) :
    RealizedAt h n := by
  choose b hb using (fun k : ℕ => test (k+1) (Nat.succ_pos _))
  let p := fun k => lower (k+1) (b k)
  let q := fun k => upper (k+1) (b k)
  have cube : ∀ k, p k ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
    intro k
    constructor
    · intro a
      change 0 ≤ ((b k a).val:ℝ) / (↑(k+1:ℕ):ℝ)
      positivity
    · intro a
      apply (div_le_iff₀ (by positivity : 0 < (↑(k+1:ℕ):ℝ))).mpr
      change ((b k a).val:ℝ) ≤ 1 * _
      rw [one_mul]
      exact_mod_cast Nat.le_of_lt_succ (b k a).isLt
  obtain ⟨r,hr,φ,hφ,hp⟩ := isCompact_Icc.tendsto_subseq cube
  have lim : Tendsto (fun k => φ k+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ (φ i)) hφ.tendsto_atTop
  have hq : Tendsto (q ∘ φ) atTop (𝓝 r) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have zz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp lim
    have ll := (tendsto_pi_nhds.mp hp a).add zz
    rw [add_zero] at ll
    exact ll
  have total : ∑ a, r a = 1 := by
    apply le_antisymm
    · apply le_of_tendsto (tendsto_finsetSum univ (fun i _ => tendsto_pi_nhds.mp hp i))
      exact Eventually.of_forall fun k => (hb (φ k)).1
    · apply ge_of_tendsto (tendsto_finsetSum univ (fun i _ => tendsto_pi_nhds.mp hq i))
      exact Eventually.of_forall fun k => (hb (φ k)).2.1
  refine ⟨X,r,hr.1,total,exact_of_fits h X r hr.1 total ?_⟩
  intro j hj S
  constructor
  · apply le_of_tendsto (bound_limit hp hq X S j)
    filter_upwards [lim.eventually (eventually_ge_atTop j)] with k hk
    exact ((hb (φ k)).2.2 j hj hk S).1
  · apply ge_of_tendsto ((bound_limit hq hp X S j).add_const _)
    filter_upwards [lim.eventually (eventually_ge_atTop j)] with k hk
    exact ((hb (φ k)).2.2 j hj hk S).2

/-- The same equivalence holds on the specified cross-section because it
holds on the entire ambient space of four-variable set functions. -/
theorem pc5411 (h : Vector4) :
    (∃ n : ℕ, RealizedAt h n) ↔
      ∃ n : ℕ, ∃ X : Table n, ∀ m : ℕ, 0 < m → Level h X m := by
  constructor
  · rintro ⟨n,hr⟩
    exact ⟨n,grid_needed h hr⟩
  · rintro ⟨n,X,t⟩
    exact ⟨n,grid_sufficient h X t⟩
end Spectrum
#print axioms Spectrum.grid_needed
#print axioms Spectrum.grid_sufficient
#print axioms Spectrum.pc5411
