import Papers.WP.Proof.Combinatorics.RootedProfile.Reindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.ClassifiedCoefficient
variable {r q b w : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))
  (e : Fin (Finset.univ\U).card ≃ Fin (b+w))

/-- Degrees and physical slots of the ORIGINAL outside vertices, merely
ordered into cap and stable positions by e; no genus/geometry is replaced. -/
def orderedDegrees : Fin (b+w) → ℕ := fun j => outsideDegrees S U (e.symm j)
def orderedLengths (x : Fin r → ℝ) : ∀ j, Fin (orderedDegrees S U e j) → ℝ :=
  fun j => outsideLengths S U x (e.symm j)

def capDegreesOf : Fin b → ℕ := fun j => orderedDegrees S U e (Fin.castAdd w j)
def stableDegreesOf : Fin w → ℕ := fun j => orderedDegrees S U e (Fin.natAdd b j)
def capLengthsOf (x : Fin r → ℝ) : ∀ j, Fin (capDegreesOf S U e j) → ℝ :=
  fun j => orderedLengths S U e x (Fin.castAdd w j)
def stableLengthsOf (x : Fin r → ℝ) : ∀ j, Fin (stableDegreesOf S U e j) → ℝ :=
  fun j => orderedLengths S U e x (Fin.natAdd b j)

lemma ordered_physical_pair (x : Fin r → ℝ) (j : Fin (Finset.univ\U).card) :
    (⟨outsideDegrees S U j,outsideLengths S U x j⟩ : Σ k : ℕ, Fin k → ℝ)=
      ⟨orderedDegrees S U e (e j),orderedLengths S U e x (e j)⟩ := by
  exact (congrArg (fun t : Fin (Finset.univ\U).card =>
    (⟨outsideDegrees S U t,outsideLengths S U x t⟩ : Σ k : ℕ, Fin k → ℝ))
      (e.symm_apply_apply j)).symm

lemma ordered_joined_pair (x : Fin r → ℝ) (j : Fin (b+w)) :
    (⟨orderedDegrees S U e j,orderedLengths S U e x j⟩ : Σ k : ℕ, Fin k → ℝ)=
      ⟨joinedDegrees (capDegreesOf S U e) (stableDegreesOf S U e) j,
        joinedLengths (capDegreesOf S U e) (stableDegreesOf S U e)
          (capLengthsOf S U e x) (stableLengthsOf S U e x) j⟩ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact (joined_lengths_left_pair (capDegreesOf S U e) (stableDegreesOf S U e)
      (capLengthsOf S U e x) (stableLengthsOf S U e x) i).symm
  · exact (joined_lengths_right_pair (capDegreesOf S U e) (stableDegreesOf S U e)
      (capLengthsOf S U e x) (stableLengthsOf S U e x) i).symm

/-- The exact physical-data transport is PROVED from the complete original
vertex bijection. It is not an additional result/identification premise. -/
lemma outside_joined_physical (x : Fin r → ℝ) (j : Fin (Finset.univ\U).card) :
    (⟨outsideDegrees S U j,outsideLengths S U x j⟩ : Σ k : ℕ, Fin k → ℝ)=
      ⟨joinedDegrees (capDegreesOf S U e) (stableDegreesOf S U e) (e j),
        joinedLengths (capDegreesOf S U e) (stableDegreesOf S U e)
          (capLengthsOf S U e x) (stableLengthsOf S U e x) (e j)⟩ :=
  (ordered_physical_pair S U e x j).trans (ordered_joined_pair S U e x (e j))

end WP.V5.Stage1.RootedProfile
