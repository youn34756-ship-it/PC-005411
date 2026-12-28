import Residual

open Filter Set
open scoped Topology
noncomputable section
namespace Spectrum.Sheets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Finset
open scoped Classical
variable {n : ℕ} {P : Pattern n} {x : Space} {w : W n}

theorem errZero :
    err P x w=0 ↔ (∑ i, row P w i)=1 ∧ (∑ i, col P w i)=1 ∧
      ∀ S, raw P w S=target x S * Real.log 2 := by
  have h (t : ℝ) : 0≤sq t := mul_self_nonneg t
  have e (t : ℝ) : sq t=0 ↔ t=0 := by simp [sq]
  unfold err
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (h _) (h _)) (sum_nonneg (fun i _ => h _)),
    add_eq_zero_iff_of_nonneg (h _) (h _),sum_eq_zero_iff_of_nonneg (fun i _ => h _)]
  simp only [Finset.mem_univ,forall_true_left,e,sub_eq_zero,and_assoc]

def asGrid (P : Pattern n) (w : W n) (h : live P w)
    (a : (∑ i, row P w i)=1) (b : (∑ i, col P w i)=1) : Diagram n :=
  ⟨⟨_,(margins h).1,a⟩,⟨_,(margins h).2,b⟩,P.color⟩

theorem rawGrid (h : live P w) (a : (∑ i, row P w i)=1) (b : (∑ i, col P w i)=1)
    (S : Finset Index) :
    raw P w S / Real.log 2=gridVector (asGrid P w h a b) S := by
  unfold gridVector vectorOf bits hnat raw
  congr 1
  simp only [zero_sub]
  trans ∑ i, area P w i * -Real.log (∑ j ∈ fiber P S i, area P w j)
  swap
  ·
    apply Finset.sum_congr rfl
    intro i _
    have r : labels P = labelGrid (asGrid P w h a b) := rfl
    have g : area P w = (gridLaw (asGrid P w h a b)).p := rfl
    simp only [fiber,r,g,wt]
    congr 4
    ext j
    simp
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ m
  have e : area P w i=0 := le_antisymm (le_of_not_gt (mt (areaLive h i).mp m))
    (mul_nonneg ((margins h).1 _) ((margins h).2 _))
  rw [e,zero_mul]

theorem realizeGrid (h : live P w) (u : err P x w=0) : target x∈entropic := by
  obtain ⟨a,b,e⟩ := errZero.mp u
  have j : target x=gridVector (asGrid P w h a b) := by
    funext S;rw [←rawGrid,e,mul_div_cancel_right₀ _ basePos.ne']
  rw [j];exact ⟨_,diagramRealized _⟩

def extract (D : Diagram n) : Pattern n :=
  ⟨univ.filter (fun i => 0<D.row.p i),univ.filter (fun i => 0<D.col.p i),D.colors⟩

def weights (D : Diagram n) : W n := Fin.append D.row.p D.col.p

theorem unpack (D : Diagram n) :
    row (extract D) (weights D)=D.row.p ∧ col (extract D) (weights D)=D.col.p := by
  constructor
  · funext i
    simp [row,extract,weights]
    exact fun h => le_antisymm (D.row.nonneg i) h
  funext i
  unfold col weights;rw [Fin.append_right];simp [extract]
  exact fun h => le_antisymm (D.col.nonneg i) h

theorem encodeGrid {D : Diagram n} (p : proper D) (e : gridVector D=target x) :
    matching (extract D) ∧ live (extract D) (weights D) ∧ err (extract D) x (weights D)=0 := by
  obtain ⟨r,c⟩ := unpack D
  have h : live (extract D) (weights D) := by unfold live;rw [r,c];simp [extract]
  have a : (∑ i, row (extract D) (weights D) i)=1 := by rw [r,D.row.total]
  have b : (∑ i, col (extract D) (weights D) i)=1 := by rw [c,D.col.total]
  have k (i : Cell n) (m : i∈active (extract D)) : 0<(gridLaw D).p i := by
    have t := (areaLive h i).mpr m
    rw [area,r,c] at t
    exact t
  refine ⟨fun i j v q => p i v (k _ j) (k _ q),h,errZero.mpr ⟨a,b,?_⟩⟩
  have w : asGrid (extract D) (weights D) h a b=D := by
    have same (u v : Law (Fin n)) (j : u.p=v.p) : u=v := by
      cases u;cases v;cases j;rfl
    exact congrArg₂ (fun A B => Diagram.mk A B D.colors)
      (same ⟨_,(margins h).1,a⟩ D.row r) (same ⟨_,(margins h).2,b⟩ D.col c)
  intro S
  apply (div_eq_iff basePos.ne').mp
  rw [rawGrid h a b,w,e]

#print axioms errZero
#print axioms rawGrid
#print axioms realizeGrid
#print axioms unpack
#print axioms encodeGrid
end Spectrum.Sheets
