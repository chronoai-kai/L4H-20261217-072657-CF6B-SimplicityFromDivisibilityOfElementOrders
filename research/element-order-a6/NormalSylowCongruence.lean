import PrimaryOrderCounts
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.SubMulAction

open scoped Pointwise
open Subgroup MulAction

namespace OrderDivisibilityPrimary

/-- A prime-order element outside a normal subgroup fixes a Sylow subgroup for
each prime of that normal subgroup. If the mixed order is missing, that Sylow
subgroup has cardinality congruent to one. -/
theorem normal_sylow_card_modeq {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (different : p ≠ q)
    (missing : ∀ x : G, ¬ p * q ∣ orderOf x)
    (N : Subgroup G) [N.Normal] (avoids : ¬ q ∣ Nat.card N)
    (z : G) (zOrder : orderOf z = q) (Q : Sylow p N) :
    Nat.card Q ≡ 1 [MOD q] := by
  let C := zpowers z
  let : MulDistribMulAction C N :=
    MulDistribMulAction.compHom N ((MulAut.conjNormal (H := N)).comp C.subtype)
  have cGroup : IsPGroup q C := IsPGroup.iff_card.mpr ⟨1, by
    change Nat.card (zpowers z) = q ^ 1
    rw [Nat.card_zpowers, zOrder, pow_one]⟩
  have few : ¬ q ∣ Nat.card (Sylow p N) := fun d =>
    avoids (d.trans (Q.card_dvd_index.trans Q.index_dvd_card))
  obtain ⟨P, hP⟩ := cGroup.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p N) few
  let stable : SubMulAction C N :=
    { carrier := (P : Set N)
      smul_mem' := by
        intro c x hx
        have eq : c • P = P := mem_fixedPoints.mp hP c
        rw [← eq]
        exact smul_mem_pointwise_smul x c (P : Subgroup N) hx }
  have onlyOne (y : stable) (hy : y ∈ fixedPoints C stable) : (y : N) = 1 := by
    by_contra ne
    let yP : P := ⟨y.val, y.property⟩
    have yNe : yP ≠ 1 := fun eq => ne (congrArg Subtype.val eq)
    obtain ⟨k, hk⟩ := P.isPGroup' yP
    have dividesP : p ∣ orderOf yP := by
      have orderNe : orderOf yP ≠ 1 := fun eq => yNe (orderOf_eq_one_iff.mp eq)
      obtain ⟨r, rPrime, rDivides⟩ := Nat.exists_prime_and_dvd orderNe
      have same : r = p := Nat.prime_eq_prime_of_dvd_pow rPrime hp.out
        (rDivides.trans (orderOf_dvd_of_pow_eq_one hk))
      exact same ▸ rDivides
    let w := (y : N).val
    have wOrder : orderOf w = orderOf yP :=
      orderOf_injective (N.subtype.comp (P : Subgroup N).subtype)
        (N.subtype_injective.comp (P : Subgroup N).subtype_injective) _
    let zC : C := ⟨z, mem_zpowers z⟩
    have stabilized := congrArg (fun x : stable => (x : N)) (mem_fixedPoints.mp hy zC)
    change ((zC • y : stable) : N) = (y : N) at stabilized
    rw [SubMulAction.val_smul] at stabilized
    change MulAut.conjNormal (H := N) (zC : G) (y : N) = (y : N) at stabilized
    have conjugate : z * w * z⁻¹ = w := by
      simpa only [MulAut.conjNormal_apply] using
        congrArg (fun h : N => (h : G)) stabilized
    have commute : Commute z w := by
      show z * w = w * z
      calc
        z * w = (z * w * z⁻¹) * z := by simp [mul_assoc]
        _ = w * z := congrArg (· * z) conjugate
    have divides : p ∣ orderOf w := wOrder.symm ▸ dividesP
    let x := w ^ (orderOf w / p)
    have xOrder : orderOf x = p := orderOf_pow_orderOf_div (orderOf_pos w).ne' divides
    have comm : Commute x z := (commute.pow_right _).symm
    have co : (orderOf x).Coprime (orderOf z) := by
      rw [xOrder, zOrder]
      exact (Nat.coprime_primes hp.out hq.out).mpr different
    apply missing (x * z)
    rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime co, xOrder, zOrder]
  let oneStable : stable := ⟨1, (P : Subgroup N).one_mem⟩
  have oneFixed : oneStable ∈ fixedPoints C stable := by
    intro c
    apply Subtype.ext
    change MulAut.conjNormal (H := N) (c : G) 1 = 1
    exact map_one _
  have fixedSize : Nat.card (fixedPoints C stable) = 1 := by
    let : Unique (fixedPoints C stable) :=
      ⟨⟨oneStable, oneFixed⟩, fun y => Subtype.ext (Subtype.ext (onlyOne y.val y.property))⟩
    simp
  have result := cGroup.card_modEq_card_fixedPoints stable
  rw [fixedSize] at result
  exact Nat.card_congr (Q.equiv P).toEquiv ▸ result

end OrderDivisibilityPrimary

#print axioms OrderDivisibilityPrimary.normal_sylow_card_modeq
