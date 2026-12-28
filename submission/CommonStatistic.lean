import Statistic

open Finset
noncomputable section
namespace Spectrum
open scoped Classical

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem posteriorSwap (L : Law Ω) (X : Ω → A) (K U : Ω → B) (w : Ω) :
    posterior L X (joinVar K U) w=posterior L X (joinVar U K) w := by
  funext a
  simp [posterior,wt,joinVar,and_comm]

theorem posteriorDetermined (L : Law Ω) (X : Ω → A) (K U : Ω → B)
    (h : bits L (joinVar X (joinVar K U))+bits L U =
      bits L (joinVar X U)+bits L (joinVar K U)) :
    determines L U (posterior L X (joinVar K U)) := by
  intro w v p q t
  rw [posteriorEq L X K U h w p,posteriorEq L X K U h v q]
  funext i
  simp [posterior,t]

theorem doubleMarkov (L : Law Ω) (X : Ω → A) (K U : Ω → B)
    (h : bits L (joinVar X (joinVar K U))+bits L U =
      bits L (joinVar X U)+bits L (joinVar K U))
    (g : bits L (joinVar X (joinVar K U))+bits L K =
      bits L (joinVar X K)+bits L (joinVar K U)) :
    determines L K (posterior L X (joinVar K U)) ∧
    determines L U (posterior L X (joinVar K U)) := by
  refine ⟨?_,posteriorDetermined L X K U h⟩
  rw [show posterior L X (joinVar K U)=posterior L X (joinVar U K) from
    funext (posteriorSwap L X K U)]
  apply posteriorDetermined
  rw [bitsSame (Y:=joinVar X (joinVar K U)) L (by simp [joinVar,and_comm]),
      bitsSame (X:=joinVar U K) (Y:=joinVar K U) L (by simp [joinVar,and_comm])]
  exact g

theorem betweenBounds (L : Law Ω) (X Y : Ω → A) (K U : Ω → B)
    {C : Type} [Fintype C] (W : Ω → C)
    (d : determines L K W) (e : determines L U W)
    (a : bits L (joinVar X W) + bits L (joinVar K U) ≤
      bits L (joinVar X (joinVar K U)) + bits L W)
    (b : bits L (joinVar Y W) + bits L (joinVar K U) ≤
      bits L (joinVar Y (joinVar K U)) + bits L W) :
    bits L (joinVar X Y)+3*bits L (joinVar K U) ≤
      bits L (joinVar X (joinVar K U)) + bits L (joinVar Y (joinVar K U)) +
      bits L K + bits L U := by
  have m := conditional L X Y W
  have n := conditional L K U W
  have i := supportBits (X:=K) (Y:=joinVar K W) L
    (fun u v p q t => Prod.ext t (d u v p q t))
  have j := supportBits (X:=U) (Y:=joinVar U W) L
    (fun u v p q t => Prod.ext t (e u v p q t))
  have f (I J : Ω → A) := (bitOrder (X:=joinVar I (joinVar J W)) (Y:=joinVar I J)
    L (fun _ _ t => by simp only [joinVar,Prod.mk.injEq] at t ⊢;exact ⟨t.1,t.2.1⟩)).1
  have t := (bitOrder (X:=joinVar K (joinVar U W)) (Y:=joinVar K U)
    L (fun _ _ t => by simp only [joinVar,Prod.mk.injEq] at t ⊢;exact ⟨t.1,t.2.1⟩)).1
  linarith [f X Y]

#print axioms posteriorSwap
#print axioms posteriorDetermined
#print axioms doubleMarkov
#print axioms betweenBounds
end Spectrum
