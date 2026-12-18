import NormalSylowCongruence
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace OrderDivisibilityA6

abbrev A6 := alternatingGroup (Fin 6)

private theorem size : Nat.card A6 = 360 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem powers (x : A6) : x ^ 4 = 1 ∨ x ^ 3 = 1 ∨ x ^ 5 = 1 := by
  revert x
  decide +kernel

private theorem orders (x : A6) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4 ∨ orderOf x = 5 := by
  rcases powers x with h | h | h
  · have d : orderOf x ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h
    obtain ⟨e, he, eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp d
    have exponents : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases exponents with rfl | rfl | rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
  · rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _
        (orderOf_dvd_of_pow_eq_one h) with h | h <;> omega
  · rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _
        (orderOf_dvd_of_pow_eq_one h) with h | h <;> omega

private theorem order_prime_iff {G : Type*} [Group G] {p : ℕ} (prime : p.Prime) (g : G) :
    orderOf g = p ↔ g ^ p = 1 ∧ g ≠ 1 := by
  constructor
  · intro eq
    refine ⟨orderOf_dvd_iff_pow_eq_one.mp (eq ▸ dvd_rfl), ?_⟩
    intro one
    exact prime.ne_one (by simpa [one] using eq.symm)
  · rintro ⟨power, ne⟩
    exact (prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one power)).resolve_left
      (fun eq => ne (orderOf_eq_one_iff.mp eq))

private def power5 (x : A6) : Bool := decide (x ^ 5 = 1 ∧ x ≠ 1)
private def oddPrimePower (x : A6) : Bool :=
  decide ((x ^ 3 = 1 ∨ x ^ 5 = 1) ∧ x ≠ 1)

private theorem count5 : Nat.card {x : A6 // orderOf x = 5} = 144 := by
  let P : A6 → Prop := fun x => power5 x = true
  have eq (x : A6) : orderOf x = 5 ↔ P x := by
    rw [order_prime_iff (by decide)]
    simp [P, power5]
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq), Nat.card_eq_fintype_card, Fintype.card_subtype P]
  decide +kernel

private theorem countOdd : Nat.card {x : A6 // orderOf x = 3 ∨ orderOf x = 5} = 224 := by
  let P : A6 → Prop := fun x => oddPrimePower x = true
  have eq (x : A6) : orderOf x = 3 ∨ orderOf x = 5 ↔ P x := by
    rw [order_prime_iff (by decide : Nat.Prime 3), order_prime_iff (by decide : Nat.Prime 5)]
    simp only [P, oddPrimePower, decide_eq_true_eq]
    tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq), Nat.card_eq_fintype_card, Fintype.card_subtype P]
  decide +kernel

#print axioms size
#print axioms powers
#print axioms count5
#print axioms countOdd

private theorem source_order_from_prime_image {G : Type*} [Group G]
    (f : G ≃ A6) (matching : ∀ x, orderOf x ∣ orderOf (f x))
    {x : G} {p : ℕ} (prime : p.Prime) (image : orderOf (f x) = p) :
    orderOf x = p := by
  apply (prime.eq_one_or_self_of_dvd _ (image ▸ matching x)).resolve_left
  intro eq
  have one := orderOf_eq_one_iff.mp eq
  rw [one, OrderDivisibilityPrimary.sends_one f matching, orderOf_one] at image
  exact prime.ne_one image.symm

private theorem contains_five_elements {G : Type*} [Group G] [Finite G]
    (sizeG : Nat.card G = 360) (N : Subgroup G) [N.Normal] (divides : 5 ∣ Nat.card N)
    (g : G) (gOrder : orderOf g = 5) : g ∈ N := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a, aOrder⟩ := exists_prime_orderOf_dvd_card' 5 divides
  let cyclicSylow (x : G) (xOrder : orderOf x = 5) : Sylow 5 G := by
    have xCard : Nat.card (Subgroup.zpowers x) = 5 := (Nat.card_zpowers x).trans xOrder
    have fiveGroup : IsPGroup 5 (Subgroup.zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [xCard, pow_one])
    exact fiveGroup.toSylow fun bad => by
      have d : 25 ∣ Nat.card G := by
        rw [← (Subgroup.zpowers x).card_mul_index, xCard]
        exact Nat.mul_dvd_mul_left 5 bad
      exact (by decide : ¬ 25 ∣ 360) (sizeG ▸ d)
  have liftedOrder : orderOf (a : G) = 5 :=
    (orderOf_injective N.subtype N.subtype_injective a).trans aOrder
  let P := cyclicSylow (a : G) liftedOrder
  let Q := cyclicSylow g gOrder
  have pInside : (P : Subgroup G) ≤ N := Subgroup.zpowers_le.mpr a.property
  have gInside : g ∈ (Q : Subgroup G) := Subgroup.mem_zpowers g
  obtain ⟨x, eq⟩ := MulAction.exists_smul_eq G P Q
  rw [← eq, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at gInside
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp gInside
  exact (inferInstance : N.Normal).conj_mem y (pInside hy) x

private theorem count_to_normal {G : Type*} [Group G] [Finite G]
    (f : G ≃ A6) (N : Subgroup G) (pred : A6 → Prop)
    (contains : ∀ a, pred a → f.symm a ∈ N) :
    Nat.card {a : A6 // pred a} ≤ Nat.card N :=
  Nat.card_le_card_of_injective
    (fun a => ⟨f.symm a.val, contains a.val a.property⟩)
    (fun _ _ eq => Subtype.ext (f.symm.injective (congrArg Subtype.val eq)))

private theorem power_congruence_impossible (p e : ℕ) (small : p = 2 ∨ p = 3)
    (pos : 0 < e) (divides : p ^ e ∣ 360) : ¬ p ^ e ≡ 1 [MOD 5] := by
  intro congruent
  rcases small with rfl | rfl
  · have bound : e ≤ 3 := by
      by_contra! big
      exact (by decide : ¬ 16 ∣ 360) ((pow_dvd_pow 2 big).trans divides)
    interval_cases e <;> contradiction
  · have bound : e ≤ 2 := by
      by_contra! big
      exact (by decide : ¬ 27 ∣ 360) ((pow_dvd_pow 3 big).trans divides)
    interval_cases e <;> contradiction

/-- The admitted simplicity statement holds when the comparison group is A6. -/
theorem simple_of_a6 {G : Type*} [Group G] [Finite G] (f : G ≃ A6)
    (matching : ∀ x, orderOf x ∣ orderOf (f x)) : IsSimpleGroup G := by
  have sizeG : Nat.card G = 360 := (Nat.card_congr f).trans size
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [sizeG]; decide)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨z, zOrder⟩ := exists_prime_orderOf_dvd_card' 5 (G := G) (by rw [sizeG]; decide)
  refine ⟨fun N _ => ?_⟩
  by_cases isTop : N = ⊤
  · exact Or.inr isTop
  left
  have dividesG : Nat.card N ∣ 360 := sizeG ▸ N.card_subgroup_dvd_card
  have less : Nat.card N < 360 := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by decide) dividesG)
    intro eq
    exact isTop ((Subgroup.card_eq_iff_eq_top N).mp (eq.trans sizeG.symm))
  by_cases fiveDivides : 5 ∣ Nat.card N
  · have bound := count_to_normal f N (fun a => orderOf a = 5) (fun a ha =>
      contains_five_elements sizeG N fiveDivides (f.symm a)
        (source_order_from_prime_image f matching (by decide) (by simpa using ha)))
    rw [count5] at bound
    have sizes : ∀ n : Fin 360, n.val ∣ 360 → 144 ≤ n.val → n.val = 180 := by
      decide +kernel
    have half : Nat.card N = 180 := sizes ⟨Nat.card N, less⟩ dividesG bound
    have indexTwo : N.index = 2 := by
      have h := N.card_mul_index
      rw [half, sizeG] at h
      omega
    have oddIn (g : G) (h : orderOf g = 3 ∨ orderOf g = 5) : g ∈ N := by
      let quotient := QuotientGroup.mk' N
      have d1 := orderOf_map_dvd quotient g
      have d2 := orderOf_dvd_natCard (quotient g)
      rw [← N.index_eq_card, indexTwo] at d2
      have one : orderOf (quotient g) = 1 := by
        rcases h with h | h <;> rw [h] at d1
        · exact Nat.dvd_one.mp (Nat.dvd_gcd d1 d2)
        · exact Nat.dvd_one.mp (Nat.dvd_gcd d1 d2)
      exact (QuotientGroup.eq_one_iff (N := N) g).mp (orderOf_eq_one_iff.mp one)
    have allOdd := count_to_normal f N (fun a => orderOf a = 3 ∨ orderOf a = 5) (by
      intro a ha
      apply oddIn
      rcases ha with ha | ha
      · exact Or.inl (source_order_from_prime_image f matching (by decide) (by simpa using ha))
      · exact Or.inr (source_order_from_prime_image f matching (by decide) (by simpa using ha)))
    rw [countOdd, half] at allOdd
    omega
  · apply (Subgroup.eq_bot_iff_card N).mpr
    by_contra nontrivial
    obtain ⟨p, prime, pDivides⟩ := Nat.exists_prime_and_dvd nontrivial
    have divides360 := pDivides.trans dividesG
    have primeOptions : ∀ x : Fin 361, x.val.Prime → x.val ∣ 360 →
        x.val = 2 ∨ x.val = 3 ∨ x.val = 5 := by decide +kernel
    have small : p = 2 ∨ p = 3 := by
      rcases primeOptions ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) divides360)⟩
          prime divides360 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (fiveDivides (h ▸ pDivides)).elim
    let : Fact p.Prime := ⟨prime⟩
    let P : Sylow p N := Classical.choice inferInstance
    have missing (x : G) : ¬ p * 5 ∣ orderOf x := by
      intro d
      have image := d.trans (matching x)
      rcases small with rfl | rfl <;>
        rcases orders (f x) with h | h | h | h | h <;>
        rw [h] at image <;> norm_num at image
    have pNe : p ≠ 5 := by rcases small with h | h <;> omega
    have modeq := OrderDivisibilityPrimary.normal_sylow_card_modeq pNe missing N fiveDivides z zOrder P
    obtain ⟨exponent, eq⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have pos : 0 < exponent := by
      by_contra! zero
      have one : Nat.card P = 1 := by simp [eq, Nat.eq_zero_of_le_zero zero]
      exact P.ne_bot_of_dvd_card pDivides (Subgroup.card_eq_one.mp one)
    have dvd : p ^ exponent ∣ 360 := eq ▸ ((P : Subgroup N).card_subgroup_dvd_card.trans dividesG)
    exact power_congruence_impossible p exponent small pos dvd (eq ▸ modeq)

#print axioms simple_of_a6

end OrderDivisibilityA6
