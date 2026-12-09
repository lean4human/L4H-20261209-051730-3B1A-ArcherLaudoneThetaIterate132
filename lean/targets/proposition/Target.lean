import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Iterate

/-- The image of the label `x` in a one-line permutation of `{1, …, n}`. -/
def ArcherLaudone132.image (p : List ℕ) (x : ℕ) : ℕ :=
  p.getD (x - 1) 0

/-- Read the cycle of `m` from `m` up to its first return. -/
def ArcherLaudone132.cycleFrom (p : List ℕ) (m : ℕ) : List ℕ :=
  m :: ((List.range p.length).map fun i => (image p)^[i + 1] m).takeWhile (· ≠ m)

/-- The cycles in standard form start at their largest element. -/
def ArcherLaudone132.IsLeader (p : List ℕ) (m : ℕ) : Prop :=
  ∀ y ∈ cycleFrom p m, y ≤ m

instance (p : List ℕ) (m : ℕ) : Decidable (ArcherLaudone132.IsLeader p m) := by
  unfold ArcherLaudone132.IsLeader
  infer_instance

/-- List the cycles in increasing order of their largest elements and erase parentheses. -/
def ArcherLaudone132.theta (p : List ℕ) : List ℕ :=
  ((List.range' 1 p.length).filter fun m => decide (IsLeader p m)).flatMap (cycleFrom p)

/-- A 132 occurrence is a subsequence of the form `a, c, b` with `a < b < c`. -/
def ArcherLaudone132.contains132 (p : List ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b].Sublist p

/-- The one-line permutations of size `n` that avoid 132 through the second iterate. -/
def ArcherLaudone132.avoiders (n : ℕ) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ ∀ i ≤ 2, ¬ contains132 (theta^[i] p)}

/-- Archer–Laudone, arXiv:2407.06338v1, Conjecture 4.5, the formula for `t_n^2(132)`. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (ArcherLaudone132.avoiders n).ncard =
      let m := n / 3
      if n % 3 = 0 then m ^ 3 + 3 * m ^ 2 + 2 * m - 1
      else if n % 3 = 1 then m ^ 3 + 4 * m ^ 2 + 4 * m
      else m ^ 3 + 5 * m ^ 2 + 7 * m + 2
