import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Graft
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedStrict
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.PatchRoot

/-! Validity of the assembled spine at the true incoming angle of each branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot FiniteForestCoding RootForestAddresses

def graftSeed (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2)) : RootInfiniteSeed :=
  ⟨redPatch s,x,(blackNodeEquiv s).symm i,(fun j => f (blackNodeEquiv s j.val)),v⟩

theorem valid_prepend (θ : ℝ) (a : SpineStep) (v : Trajectory)
    (ha : ValidStep θ a) (hv : ValidTrajectory (continuationType a) v) :
    ValidTrajectory θ (consTrajectory a v) := by
  rintro (_|n)
  · exact ha
  cases n with
  | zero => exact hv 0
  | succ n => exact hv (n + 1)

theorem valid_assemble_at (θ : ℝ) (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Trajectory) (hx : StrictAdmissible θ s x)
    (hf : ∀ j, StrictAdmissible (graftLeafIncoming θ s x j) (f j).1 (f j).2)
    (hv : ValidTrajectory (graftLeafIncoming θ s x i) v) :
    ValidTrajectory θ (assemble s x i f v) := by
  induction s generalizing θ with
  | nil => cases i; exact hv
  | node u l r hl hr =>
    cases u
    obtain ⟨_,_,ha,hb,hs,hp,hL,hR⟩ := hx
    cases i with
    | inl i =>
      rw [assemble_left]
      refine valid_prepend _ _ _ ?_ (hl _ _ i _ hL (fun j => hf (.inl j)) hv)
      have hg := strictAdmissible_graft _ _ _ (fun j => (f (.inr j)).1)
        (fun j => (f (.inr j)).2) hR (fun j => hf (.inr j))
      exact ⟨hb,ha,hs.trans_eq (add_comm _ _),(add_comm _ _).trans_lt hp,hg⟩
    | inr i =>
      rw [assemble_right]
      refine valid_prepend _ _ _ ?_ (hr _ _ i _ hR (fun j => hf (.inr j)) hv)
      have hg := strictAdmissible_graft _ _ _ (fun j => (f (.inl j)).1)
        (fun j => (f (.inl j)).2) hL (fun j => hf (.inl j))
      exact ⟨ha,hb,hs,hp,hg⟩

theorem valid_assemble (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2))
    (hx : BlobPatchCell (redPatch s) x)
    (hf : ∀ j, StrictAdmissible (Real.pi / 2) (f j).1 (f j).2) :
    ValidTrajectory 0 (assemble s x i f v.val) := by
  have hs : StrictAdmissible 0 s x := by
    simpa [patchIncomingType,RootPortRed,redPatch] using hx.1
  have hle := redIncoming_graftLeafIncoming_le_half s x hx
  apply valid_assemble_at _ _ _ _ _ _ hs
  · exact fun j => strict_of_incoming_le _ _
      (graftLeafIncoming_bounds_of_strict _ _ _ hs j).1 (hle j) (hf j)
  rintro (_|n)
  · obtain ⟨ha,hb,hc,hd,he⟩ := v.property 0
    exact ⟨ha,hb,(hle i).trans_lt hc,hd,he⟩
  · exact v.property (n+1)

end WP.V5.Brownian.BC.P0AuthorRebase
