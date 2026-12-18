import Target
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace OrderSixty

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem mem_normal_of_order_eq_prime {N : Subgroup G} [N.Normal]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card N)
    (hsquare : ¬ p * p ∣ Nat.card G) {g : G} (hg : orderOf g = p) :
    g ∈ N := by
  have hc : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
    rw [← N.index_eq_card, N.card_mul_index]
  have hq : ¬ p ∣ Nat.card (G ⧸ N) := by
    intro h
    exact hsquare (hc ▸ Nat.mul_dvd_mul hdvd h)
  have hmap : orderOf (QuotientGroup.mk' N g) ∣ p :=
    hg ▸ orderOf_map_dvd (QuotientGroup.mk' N) g
  have hone : orderOf (QuotientGroup.mk' N g) = 1 :=
    ((Nat.dvd_prime hp).mp hmap).resolve_right fun he =>
      hq (he ▸ orderOf_dvd_natCard (QuotientGroup.mk' N g))
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hone)

private def orderFiberIn (N : Subgroup G) (p : ℕ)
    (h : ∀ g : G, orderOf g = p → g ∈ N) :
    {g : G // orderOf g = p} ↪ N where
  toFun g := ⟨g.val, h g.val g.property⟩
  inj' := fun _ _ hab => Subtype.ext (congrArg (fun z : N => (z : G)) hab)

private theorem two_fibers_card_le (N : Subgroup G) {p q : ℕ} (hneq : p ≠ q)
    (hp : ∀ g : G, orderOf g = p → g ∈ N)
    (hq : ∀ g : G, orderOf g = q → g ∈ N) :
    Nat.card {g : G // orderOf g = p} + Nat.card {g : G // orderOf g = q}
      ≤ Nat.card N := by
  let embed : ({g : G // orderOf g = p} ⊕ {g : G // orderOf g = q}) → N :=
    Sum.elim (orderFiberIn N p hp) (orderFiberIn N q hq)
  have hinj : Function.Injective embed := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl ((orderFiberIn N p hp).injective h)
    · have hab : a.val = b.val := congrArg Subtype.val h
      exact (hneq (a.property.symm.trans (hab ▸ b.property))).elim
    · have hab : b.val = a.val := congrArg Subtype.val h.symm
      exact (hneq (b.property.symm.trans (hab ▸ a.property))).elim
    · exact congrArg Sum.inr ((orderFiberIn N q hq).injective h)
  rw [← Nat.card_sum]
  exact Nat.card_le_card_of_injective embed hinj

/-- The element counts of orders three and five rule out every proper
nontrivial normal subgroup of order divisible by an odd prime. -/
theorem normal_card_two_or_four_of_order_sixty (N : Subgroup G) [N.Normal]
    (hG : Nat.card G = 60)
    (h3 : Nat.card {g : G // orderOf g = 3} = 20)
    (h5 : Nat.card {g : G // orderOf g = 5} = 24)
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    Nat.card N = 2 ∨ Nat.card N = 4 := by
  have hdvd : Nat.card N ∣ 60 := hG ▸ N.card_subgroup_dvd_card
  have hn1 : Nat.card N ≠ 1 := fun h => hbot (N.eq_bot_of_card_eq h)
  have hn60 : Nat.card N ≠ 60 := fun h => htop (N.eq_top_of_card_eq (h.trans hG.symm))
  have three : 3 ∣ Nat.card N → ∀ g : G, orderOf g = 3 → g ∈ N :=
    fun hdvd _ hg => mem_normal_of_order_eq_prime (by decide) hdvd
      (by rw [hG]; decide) hg
  have five : 5 ∣ Nat.card N → ∀ g : G, orderOf g = 5 → g ∈ N :=
    fun hdvd _ hg => mem_normal_of_order_eq_prime (by decide) hdvd
      (by rw [hG]; decide) hg
  have h3bound : 3 ∣ Nat.card N → 20 ≤ Nat.card N := by
    intro h
    simpa only [h3] using Nat.card_le_card_of_injective _ (orderFiberIn N 3 (three h)).injective
  have h5bound : 5 ∣ Nat.card N → 24 ≤ Nat.card N := by
    intro h
    simpa only [h5] using Nat.card_le_card_of_injective _ (orderFiberIn N 5 (five h)).injective
  have hn30 : Nat.card N ≠ 30 := by
    intro h
    have hbig := two_fibers_card_le N (show (3 : ℕ) ≠ 5 by decide)
      (three (h ▸ (by decide : 3 ∣ 30))) (five (h ▸ (by decide : 5 ∣ 30)))
    rw [h3, h5, h] at hbig
    omega
  have hc := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdivisors : Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide +kernel
  rw [hdivisors] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  omega

/-- An element of order five centralizes any normal subgroup of size two
or four, since its permutation action on that subgroup has order below five. -/
theorem order_ten_of_normal_two_or_four (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2 ∨ Nat.card N = 4) (z : G) (hz : orderOf z = 5) :
    ∃ g : G, orderOf g = 10 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₂ : 2 ∣ Nat.card N := by
    rcases hN with h | h
    · exact h ▸ (by decide : 2 ∣ 2)
    · exact h ▸ (by decide : 2 ∣ 4)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 h₂
  let forget : MulAut N →* Equiv.Perm N :=
    { toFun := fun f => f.toEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let act : G →* Equiv.Perm N := forget.comp MulAut.conjNormal
  have horder : orderOf (act z) ∣ 5 := hz ▸ orderOf_map_dvd act z
  have hno : ¬ 5 ∣ Nat.card (Equiv.Perm N) := by
    rw [Nat.card_perm]
    rcases hN with h | h <;> rw [h] <;> decide
  have hone : act z = 1 := by
    apply orderOf_eq_one_iff.mp
    exact ((Nat.dvd_prime (show (5 : ℕ).Prime by decide)).mp horder).resolve_right
      (fun h => hno (h ▸ orderOf_dvd_natCard (act z)))
  have hconj : z * (a : G) * z⁻¹ = (a : G) :=
    congrArg (fun f : Equiv.Perm N => (f a : G)) hone
  have hcomm : Commute (a : G) z := by
    unfold Commute SemiconjBy
    calc
      (a : G) * z = (z * (a : G) * z⁻¹) * z := by rw [hconj]
      _ = z * (a : G) := by group
  have ha' : orderOf (a : G) = 2 := (Subgroup.orderOf_coe a).trans ha
  have hcop : (orderOf (a : G)).Coprime (orderOf z) := by rw [ha', hz]; decide
  refine ⟨(a : G) * z, ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ha', hz]

theorem simple_of_order_sixty_and_fibers
    (hG : Nat.card G = 60) (h3 : Nat.card {g : G // orderOf g = 3} = 20)
    (h5 : Nat.card {g : G // orderOf g = 5} = 24)
    (hno : ∀ g : G, orderOf g ≠ 10) : IsSimpleGroup G := by
  let _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  refine ⟨?_⟩
  intro N _
  by_contra! h
  have hN := normal_card_two_or_four_of_order_sixty N hG h3 h5 h.1 h.2
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 5 (by rw [hG]; decide)
  obtain ⟨g, hg⟩ := order_ten_of_normal_two_or_four N hN z hz
  exact hno g hg

omit [Finite G] in
/-- On a comparison group whose nonidentity element orders are prime, the
divisibility bijection preserves each individual order. -/
theorem eq_order_of_prime_spectrum {S : Type*} [Group S] (f : G ≃ S)
    (hmatch : ∀ g : G, orderOf g ∣ orderOf (f g))
    (hs : ∀ x : S, orderOf x = 1 ∨ (orderOf x).Prime) (g : G) :
    orderOf g = orderOf (f g) := by
  have hpre : f.symm 1 = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by simpa using hmatch (f.symm 1)))
  have h1 : f 1 = 1 := by
    simpa using congrArg f hpre.symm
  rcases hs (f g) with h | h
  · exact (Nat.dvd_one.mp (h ▸ hmatch g)).trans h.symm
  · rcases (Nat.dvd_prime h).mp (hmatch g) with hg | hg
    · obtain rfl := orderOf_eq_one_iff.mp hg
      simp [h1]
    · exact hg

theorem simple_of_matching_order_sixty {S : Type*} [Group S] [Finite S]
    (f : G ≃ S) (hmatch : ∀ g : G, orderOf g ∣ orderOf (f g))
    (hcard : Nat.card S = 60) (h3 : Nat.card {x : S // orderOf x = 3} = 20)
    (h5 : Nat.card {x : S // orderOf x = 5} = 24)
    (hs : ∀ x : S, orderOf x = 1 ∨ (orderOf x).Prime) : IsSimpleGroup G := by
  have same := eq_order_of_prime_spectrum f hmatch hs
  have fiber (n : ℕ) : {g : G // orderOf g = n} ≃ {x : S // orderOf x = n} :=
    f.subtypeEquiv (fun x => by rw [same x])
  apply simple_of_order_sixty_and_fibers
    ((Nat.card_congr f).trans hcard)
    ((Nat.card_congr (fiber 3)).trans h3)
    ((Nat.card_congr (fiber 5)).trans h5)
  intro g h
  have h10 : orderOf (f g) = 10 := (same g).symm.trans h
  rcases hs (f g) with hg | hg <;> rw [h10] at hg <;> norm_num at hg

end OrderSixty
