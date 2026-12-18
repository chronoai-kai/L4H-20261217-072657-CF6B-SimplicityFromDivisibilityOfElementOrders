import OrderSixty
import Mathlib.GroupTheory.SpecificGroups.Alternating

open Equiv

namespace OrderSixty

private theorem powers_A5 :
    ∀ σ : Equiv.Perm (Fin 5), σ.sign = 1 →
      σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 5 = 1 := by
  decide +kernel

private theorem order_three_count_A5 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      σ.sign = 1 ∧ σ ≠ 1 ∧ σ ^ 3 = 1)).card = 20 := by
  decide +kernel

private theorem order_five_count_A5 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
      σ.sign = 1 ∧ σ ≠ 1 ∧ σ ^ 5 = 1)).card = 24 := by
  decide +kernel

private theorem order_is_one_or_prime_of_pow {G : Type*} [Group G]
    {z : G} {p : ℕ} (hp : p.Prime) (hpow : z ^ p = 1) :
    orderOf z = 1 ∨ (orderOf z).Prime := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h | h
  · exact Or.inl h
  · exact Or.inr (h ▸ hp)

private theorem spectrum_A5 (x : alternatingGroup (Fin 5)) :
    orderOf x = 1 ∨ (orderOf x).Prime := by
  rw [← Subgroup.orderOf_coe]
  obtain h | h | h := powers_A5 x.val (Equiv.Perm.mem_alternatingGroup.mp x.property)
  · exact order_is_one_or_prime_of_pow (by decide) h
  · exact order_is_one_or_prime_of_pow (by decide) h
  · exact order_is_one_or_prime_of_pow (by decide) h

private def orderFiber_A5_equiv (p : ℕ) (prime : p.Prime) :
    {x : alternatingGroup (Fin 5) // orderOf x = p} ≃
      {σ : Equiv.Perm (Fin 5) // σ.sign = 1 ∧ σ ≠ 1 ∧ σ ^ p = 1} where
  toFun x := by
    have h : orderOf (x.val.val : Equiv.Perm (Fin 5)) = p :=
      (Subgroup.orderOf_coe x.val).trans x.property
    have hdvd : orderOf (x.val.val : Equiv.Perm (Fin 5)) ∣ p := by rw [h]
    exact ⟨x.val.val, Equiv.Perm.mem_alternatingGroup.mp x.val.property,
      fun h₁ => prime.ne_one (h.symm.trans (orderOf_eq_one_iff.mpr h₁)),
      orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  invFun x := by
    let σ : alternatingGroup (Fin 5) := ⟨x.val, Equiv.Perm.mem_alternatingGroup.mpr x.property.1⟩
    refine ⟨σ, ?_⟩
    rw [← Subgroup.orderOf_coe]
    exact ((Nat.dvd_prime prime).mp (orderOf_dvd_iff_pow_eq_one.mpr x.property.2.2)).resolve_left
      (fun h => x.property.2.1 (orderOf_eq_one_iff.mp h))
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl

private theorem orderFiber_A5_card (p : ℕ) (prime : p.Prime) :
    Nat.card {x : alternatingGroup (Fin 5) // orderOf x = p} =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) =>
        σ.sign = 1 ∧ σ ≠ 1 ∧ σ ^ p = 1)).card := by
  rw [Nat.card_congr (orderFiber_A5_equiv p prime), Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun σ => by simp)

/-- The frozen implication holds for the comparison group A5. -/
theorem simple_of_matching_A5 (G : Type*) [Group G] [Finite G]
    (f : G ≃ alternatingGroup (Fin 5))
    (hmatch : ∀ g : G, orderOf g ∣ orderOf (f g)) : IsSimpleGroup G := by
  apply simple_of_matching_order_sixty f hmatch
  · rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  · rw [orderFiber_A5_card 3 (by decide)]
    exact order_three_count_A5
  · rw [orderFiber_A5_card 5 (by decide)]
    exact order_five_count_A5
  · exact spectrum_A5

end OrderSixty

#print axioms OrderSixty.simple_of_matching_A5
