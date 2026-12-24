import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMask

/-! Recover a mixed bracket by physical comparisons on its support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open Leading Cutting

theorem finite_coords {n : ℕ} {L : List ℝ} (hl : L.length = n) (hp : ∀ x ∈ L, 0 < x) :
    ∃ T : Fin n → ℝ, List.ofFn T = L ∧ ∀ i, 0 < T i := by
  subst n
  exact ⟨L.get,List.ofFn_get _,fun i => hp _ (List.get_mem _ _)⟩

theorem recover_face (d : List ℕ) (I : Finset (Fin d.length → ℕ)) (h : d.get ∈ I)
    (A B : (Fin d.length → ℕ) → ℝ)
    (he : ∀ T : Fin d.length → ℝ, (∀ i, 0 < T i) →
      ∑ e ∈ I, A e * term e (face d.get T) = ∑ e ∈ I, B e * term e (face d.get T)) :
    A d.get = B d.get := by
  have hl (L : List ℝ) (hl : L.length = d.length) (hp : ∀ x ∈ L, 0 < x) :
      blockSum I (keep d.get A) L = blockSum I (keep d.get B) L := by
    obtain ⟨T,rfl,ht⟩ := finite_coords hl hp
    rw [block_sum,block_sum]
    have hT := he T ht
    simp only [masked_term] at hT
    rw [hT]
  have hh := extract_congr d hl
  rw [extract_blockSum d I h,extract_blockSum d I h] at hh
  have hh' := (div_left_inj' (show (4 : ℝ) ^ (∑ i, d.get i) ≠ 0 by positivity)).mp hh
  simpa [keep] using hh'

open WP.External WP.V5.GenuineChildCut

theorem bracket_face (g : ℕ) (d : List ℕ) (hn : 0 < d.length)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length)
    (he : ∀ T : Fin d.length → ℝ, (∀ i, 0 < T i) →
      (actualWPModuliMeasure g d.length (face d.get T) Set.univ).toReal =
        boundaryValue g d.length (face d.get T)) :
    geometricBracket (cohomologyData g d.length) d.get = WP.mixedBracket P g d := by
  have hm : d.get ∈ degreeTuples g d.length := by
    rw [mem_degreeTuples_iff]
    simpa using hd
  have ha := recover_face d _ hm (geometricBracket (cohomologyData g d.length))
    (fun e => mixedBracket P g (List.ofFn e)) (by
      intro T ht
      have hnn (i : Fin d.length) : 0 ≤ face d.get T i := by
        unfold face
        split
        · exact le_rfl
        exact (ht _).le
      exact (he T ht).symm.trans (Numerical.volume P hn hs _ hnn))
  simpa only [List.ofFn_get] using ha

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
