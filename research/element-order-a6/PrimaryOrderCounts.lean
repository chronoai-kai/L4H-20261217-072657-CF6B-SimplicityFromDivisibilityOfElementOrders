import Target
import Mathlib.Data.Nat.Factorization.Basic

namespace OrderDivisibilityPrimary

def IsPrimary {G : Type*} [Group G] (p : ℕ) (x : G) : Prop :=
  ∃ k : ℕ, 0 < k ∧ orderOf x = p ^ k

theorem sends_one {G S : Type*} [Group G] [Group S]
    (f : G ≃ S) (matching : ∀ x : G, orderOf x ∣ orderOf (f x)) :
    f 1 = 1 := by
  obtain ⟨x, hx⟩ := f.surjective 1
  have divides := matching x
  rw [hx, orderOf_one] at divides
  have xOne : x = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp divides)
  exact xOne ▸ hx

theorem primary_iff {G S : Type*} [Group G] [Group S]
    (f : G ≃ S) (matching : ∀ x : G, orderOf x ∣ orderOf (f x))
    (spectrum : ∀ y : S, y = 1 ∨ ∃ q, q.Prime ∧ IsPrimary q y)
    {p : ℕ} (prime : p.Prime) (x : G) :
    IsPrimary p x ↔ IsPrimary p (f x) := by
  have mapsOne := sends_one f matching
  constructor
  · rintro ⟨k, hk, order⟩
    have pDivides : p ∣ orderOf x := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [order, pow_succ]
      exact dvd_mul_left _ _
    have imageDivides := pDivides.trans (matching x)
    rcases spectrum (f x) with one | ⟨q, primeQ, l, hl, imageOrder⟩
    · rw [one, orderOf_one] at imageDivides
      exact (prime.ne_one (Nat.dvd_one.mp imageDivides)).elim
    · have same : p = q := Nat.prime_eq_prime_of_dvd_pow prime primeQ
        (imageOrder ▸ imageDivides)
      exact ⟨l, hl, same ▸ imageOrder⟩
  · rintro ⟨k, hk, order⟩
    have divides := matching x
    rw [order] at divides
    obtain ⟨l, _, hOrder⟩ := (Nat.dvd_prime_pow prime).mp divides
    refine ⟨l, Nat.pos_of_ne_zero ?_, hOrder⟩
    intro zero
    have xOne : x = 1 := orderOf_eq_one_iff.mp (by simpa [zero] using hOrder)
    rw [xOne, mapsOne, orderOf_one] at order
    exact prime.ne_one (Nat.dvd_one.mp (order ▸ (show p ∣ p ^ k from by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact pow_succ p j ▸ dvd_mul_left p (p ^ j))))

/-- A divisibility matching preserves the count of nonidentity elements in
each prime-power part of a prime-power order spectrum. -/
theorem card_primary {G S : Type*} [Group G] [Group S]
    (f : G ≃ S) (matching : ∀ x : G, orderOf x ∣ orderOf (f x))
    (spectrum : ∀ y : S, y = 1 ∨ ∃ q, q.Prime ∧ IsPrimary q y)
    {p : ℕ} (prime : p.Prime) :
    Nat.card {x : G // IsPrimary p x} = Nat.card {y : S // IsPrimary p y} :=
  Nat.card_congr (f.subtypeEquiv (primary_iff f matching spectrum prime))

end OrderDivisibilityPrimary

#print axioms OrderDivisibilityPrimary.card_primary
