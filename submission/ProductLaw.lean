import SectionBounds
import BinImports

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B D : Type} [Fintype Ω] [Fintype D]

def productLaw (L : Law Ω) (R : Law D) : Law (Ω × D) where
  p := fun z => L.p z.1 * R.p z.2
  nonneg := fun w => mul_nonneg (L.nonneg _) (R.nonneg _)
  total := by rw [Fintype.sum_prod_type];simp only [←mul_sum,R.total,mul_one,L.total]

def productVar (X : Ω → A) (Y : D → B) := fun z : Ω × D => (X z.1,Y z.2)

theorem productMass (L : Law Ω) (R : Law D) (X : Ω → A) (Y : D → B) (x : A) (y : B) :
    wt (productLaw L R) (productVar X Y) (x,y) = wt L X x * wt R Y y := by
  rw [wt,wt,wt,sum_filter,sum_filter,sum_filter,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases a : X u=x <;> by_cases b : Y v=y <;> simp [productLaw,productVar,a,b]

theorem productBits (L : Law Ω) (R : Law D) (X : Ω → A) (Y : D → B) :
    bits (productLaw L R) (productVar X Y) = bits L X+bits R Y := by
  unfold bits
  rw [←add_div]
  suffices h : hnat (productLaw L R) (productVar X Y) =
      ∑ u, ∑ v, ((L.p u * (-Real.log (wt L X (X u))))*R.p v +
        L.p u*(R.p v * (-Real.log (wt R Y (Y v))))) by
    rw [h]
    simp only [sum_add_distrib,←mul_sum,←sum_mul,L.total,R.total,one_mul,mul_one,hnat]
  rw [hnat,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  change L.p u * R.p v * (-Real.log (wt (productLaw L R) (productVar X Y) (X u,Y v))) = _
  rw [productMass]
  rcases (L.nonneg u).eq_or_lt with p|p
  · simp [←p]
  rcases (R.nonneg v).eq_or_lt with q|q
  · simp [←q]
  rw [Real.log_mul (p.trans_le (wtSelf L X u)).ne' (q.trans_le (wtSelf R Y v)).ne']
  ring

theorem productVector (L : Law Ω) (R : Law D) (X : Ω → Index → A) (Y : D → Index → B) :
    vectorOf (productLaw L R) (fun z i => (X z.1 i,Y z.2 i)) = vectorOf L X + vectorOf R Y := by
  funext S
  rw [Pi.add_apply,vectorOf,vectorOf,vectorOf,←productBits]
  apply bitsSame
  intro u v
  simp only [productVar,Prod.mk.injEq,tupleEq]
  exact ⟨fun h => ⟨fun i a => (h i a).1,fun i a => (h i a).2⟩,
    fun h i a => ⟨h.1 i a,h.2 i a⟩⟩

theorem combineRealizations {h g : Vector4} {m n : ℕ} (p : RealizedAt h m) (q : RealizedAt g n) :
    RealizedAt (h+g) (m*n) := by
  obtain ⟨L,X,rfl⟩ := lawOfRealized p
  obtain ⟨R,Y,rfl⟩ := lawOfRealized q
  have : Nonempty (Fin m × Fin n) := by
    by_contra! v
    have t := (productLaw L R).total
    simp at t
  rw [←productVector]
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    realizedVector (productLaw L R) (fun z i => (X z.1 i,Y z.2 i))

#print axioms productMass
#print axioms productBits
#print axioms productVector
#print axioms combineRealizations
end Spectrum
