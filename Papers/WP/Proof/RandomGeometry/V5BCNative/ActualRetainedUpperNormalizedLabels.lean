import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourLabelBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualSignedLabelSpliceNormalization

/-! Same-root normalized signed labels after removing the genuine
complete side forest and keeping the exact original largest child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint NativeTVApplication
open FiniteAnySideBaseProposal WP.V5.Brownian.BC.Geometry

/-- The original one-quarter signed label scales on the same rooted tree
and its retained giant differ by at most the true complete side count
times the exact logarithmic mesh factor. -/
theorem actual_recorded_upper_normalized_label_bound (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, forestUpTree d))
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2)
    (ε : ℝ) (hε : 0 < ε) (hCutoff : ε ≤ Real.pi / 2)
    (hGood : forestRerootTree d k.val ∉ originalContourSmallAngleEvent ε) :
    let T := forestRerootTree d k.val
    ∃ v : NodeIndex T.1,
      let u := ComponentPruning.packAngleTree
        (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
      ∀ s : I, |((N : ℝ) + 1)^(-(1/4 : ℝ)) * finiteSignedLabelVisitValue T s -
        ((u.1.numLeaves : ℝ) + 1)^(-(1/4 : ℝ)) * finiteSignedLabelVisitValue u s| ≤
        (12 * ((completeSideMass C - 1 : ℕ) : ℝ)) *
          (((N : ℝ) + 1)^(-(1/4 : ℝ)) * (2 * (2 * Real.log (Real.pi / (2 * ε))))) := by
  intro T
  obtain ⟨v,hU,hUS,hKN,hRaw,hAmplitude⟩ := actual_rerooted_upper_child_contour_raw_label_bound d k
    hK hBlack hCells hChildren hStrict ε hε hCutoff hGood
  let u := ComponentPruning.packAngleTree
    (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
  let K := 2 * (2 * Real.log (Real.pi / (2 * ε)))
  have hT : T.1.numLeaves = N := by
    change (afterLeafSuccessors (fullForestTree d).1 k.val).numLeaves = N
    rw [afterLeafSuccessors_numLeaves]
    have hS := forestLeafCount_eq_fullForestTree_size d
    omega
  obtain ⟨hStored,hStoredBig⟩ :=
    actual_recorded_child_size (N + 1) d hN C (forestUpTree d) hRecorded
  rw [← hStored,← hU] at hStoredBig
  rw [← hU] at hStored
  change u.1.numLeaves = N + 1 - completeSideMass C at hStored
  change (N + 1)/2 < u.1.numLeaves at hStoredBig
  have hm : 0 < (u.1.numLeaves : ℝ) + 1 := by positivity
  have hSide : completeSideMass C ≤ N + 1 := by have := u.1.numLeaves_pos; omega
  have hSmall : u.1.numLeaves ≤ N := hUS.trans_eq hT
  have hPositive : 1 ≤ completeSideMass C := by omega
  have hDiff : N - u.1.numLeaves = completeSideMass C - 1 := by omega
  have hCast : (u.1.numLeaves : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hSmall 1
  have hBig : (N : ℝ) + 1 ≤ 2 * ((u.1.numLeaves : ℝ) + 1) := by
    exact_mod_cast (by omega : N + 1 ≤ 2 * (u.1.numLeaves + 1))
  refine ⟨v,?_⟩
  dsimp only
  intro s
  have hS := hRaw s
  change |finiteSignedLabelVisitValue T s - finiteSignedLabelVisitValue u s| ≤ _ at hS
  rw [hT,Nat.cast_mul,hDiff] at hS
  norm_num at hS
  have hA := hAmplitude s
  rw [hT] at hA
  have hAmp : |finiteSignedLabelVisitValue u s| ≤ 8 * ((u.1.numLeaves : ℝ) + 1) * K := by
    apply hA.trans
    apply mul_le_mul_of_nonneg_right _ hKN
    linarith
  let M : ℝ := 4 * ((completeSideMass C - 1 : ℕ) : ℝ)
  have hScale := original_signed_label_splice_normalized_error ((N : ℝ) + 1)
    ((u.1.numLeaves : ℝ) + 1) K M (finiteSignedLabelVisitValue T s)
    (finiteSignedLabelVisitValue u s) hm hCast hKN hS hAmp
  have hGap : ((N : ℝ) + 1) - ((u.1.numLeaves : ℝ) + 1) =
      ((completeSideMass C - 1 : ℕ) : ℝ) := by
    rw [← hDiff,Nat.cast_sub hSmall]
    ring
  rw [hGap] at hScale
  exact hScale.trans (by dsimp only [M,K]; ring_nf; exact le_rfl)

end WP.V5.Brownian.BC.FiniteForestCoding
