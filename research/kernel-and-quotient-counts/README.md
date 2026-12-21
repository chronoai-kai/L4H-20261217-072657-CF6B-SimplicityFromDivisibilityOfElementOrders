# Counting kernel elements and quotient fibers together

Fix a normal subgroup $N$ of $G$ and an order condition that is preserved
under taking multiples. Count the elements of $N$ whose orders satisfy
the condition. For each nonidentity element of $G/N$ whose order satisfies
it, count the whole fiber of size $|N|$. Every lift has order divisible
by its image order. The fibers are disjoint from the kernel and from each
other. The sum is therefore a lower bound for the number of elements of
$G$ satisfying the condition. Under the frozen divisibility bijection
the sum is also a lower bound for the corresponding number in $S$.

For a small example, take the cyclic group of order four and its
subgroup of order two. For the condition “even order,” the nonidentity
element of the quotient contributes its two lifts, the two generators
of order four. The involution in the kernel contributes one more.
The bound is three and all three elements have even order.

Lean verifies the combined bound in KernelQuotientCounts.lean. The
general simplicity implication still needs a violating order count or
another argument for each possible proper normal subgroup. [Earlier quotient count](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/2#issuecomment-7803104821) · [Frozen target](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/blob/6d17955b8d9b97763a5c73c4f21d4454db0cb1fe/lean/targets/proposition/Target.lean)

Compile the frozen Target.lean before checking
KernelQuotientCounts.lean. Lean 4.35.0 passed at trust level zero
with warnings treated as errors. The original additions are shared
under CC BY 4.0.
