import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.SetTheory.Cardinal.Finite

/- The marked partition and tuple definitions follow TrureTuring (Apache-2.0),
   D5/S3/Combinatorics/Partitions/DesignatedSummands.lean at
   83f09341cbb0bcc9a12ebf34cc5329ef751faf20. -/

/-- Choose one actual occurrence of each distinct positive part size. -/
def YaqubiMirzavaziri64bSecond.MarkedPartition (m : ℕ) :=
  Σ p : m.Partition, (i : p.parts.toFinset) → Fin (p.parts.count i.1)

/-- Ordered marked partitions of total size `m`, allowing empty components. -/
def YaqubiMirzavaziri64bSecond.MarkedTuple (k m : ℕ) :=
  Σ sizes : (Finset.range k).finsuppAntidiag m,
    (i : Finset.range k) → YaqubiMirzavaziri64bSecond.MarkedPartition (sizes.1 i.1)

/-- The natural number `A_k(m)` of Definition 2.1. -/
noncomputable def YaqubiMirzavaziri64bSecond.A (k m : ℕ) : ℕ :=
  Nat.card (YaqubiMirzavaziri64bSecond.MarkedTuple k m)

/-- arXiv:2611.05623v2, Conjecture 6.4(b), second congruence. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ^ 3 ∣ YaqubiMirzavaziri64bSecond.A 7 (12 * n + 11)
