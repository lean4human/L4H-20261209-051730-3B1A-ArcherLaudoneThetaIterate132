-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.FundamentalBijection.ThetaIterate

open D5.S3.Combinatorics
open D5.S3.Combinatorics.FundamentalBijection

private theorem archerLaudone_contains132_iff (p : List ℕ) :
    ArcherLaudone132.contains132 p ↔ ArrowWilfDefs.Contains [1, 3, 2] [] 3 p := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    let x : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then b else c
    refine ⟨x, ?_, ?_, ?_, by simp⟩
    · intro i hlo hhi
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · simpa [x] using hab
      · simpa [x] using hbc
    · intro i hlo hhi
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals exact hsub.subset (by simp [x])
    · simpa [x] using hsub
  · rintro ⟨x, hinc, _, hsub, _⟩
    exact ⟨x 1, x 2, x 3, hinc 1 (by decide) (by decide),
      hinc 2 (by decide) (by decide), hsub⟩

private theorem archerLaudone_avoiders_eq (n : ℕ) :
    ArcherLaudone132.avoiders n = ThetaIterateDefs.iterateAvoiders n 2 [1, 3, 2] := by
  have htheta : ArcherLaudone132.theta = ThetaFixedDefs.theta := rfl
  ext p
  simp only [ArcherLaudone132.avoiders, ThetaIterateDefs.iterateAvoiders, Set.mem_ofPred_eq,
    htheta, archerLaudone_contains132_iff]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [archerLaudone_avoiders_eq]
  exact ThetaIterate.result.1 n hn
