import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Retain the actual families of terminal motions, lifted models, and
shrinking supports when only part of the original frontier is placed. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "X" => Space Γ C
local notation "π" => OrbitSurface.projection Γ

/-- The exact endpoint and support data for a subfamily of actual contours. -/
structure ComponentwiseCutTerminalMotion {ι : Type*} (f : ι → ClosedLoop X)
    (walls ignored : Set X) where
  motion : ℕ → CompactCutIsotopy Γ C
  support : ℕ → Set X
  support_antitone : Antitone support
  support_closed : ∀ k, IsClosed (support k)
  support_limit : (⋂ k, support k) = walls ∪ ignored
  inverse_stable : ∀ n k, n ≤ k → ∀ x ∉ support n,
    ((motion k).restrict 1).symm x = ((motion n).restrict 1).symm x
  trace : ι → StraighteningTrace
  frame : ι → SL(2, ℝ)
  deck : ι → Γ
  terminal : ℕ → ι → LiftedCurve
  deck_point : ∀ i r s,
    (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
      frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement)
  initial_projection : ∀ i (t : unitInterval),
    π (frame i • (trace i).initialPoint t.val) = ((f i).map t).val
  terminal_model : ∀ k i, (trace i).IsTerminalCurve k (terminal k i)
  endpoint : ∀ k i (t : unitInterval),
    (motion k).coverLift (1, frame i • (trace i).initialPoint t.val) =
      frame i • (trace i).curvePoint (terminal k i) t.val
  terminal_mem : ∀ k i (t : unitInterval), ∃ x ∈ support k,
    x.val = π (frame i • (trace i).curvePoint (terminal k i) t.val)

/-- Keep a single original compact motion with true stabilized inverses
from the pairwise disjoint local compressions. -/
def componentwiseCutTerminalMotion_of_separated {ι σ : Type*} [Fintype σ]
    (f : ι → ClosedLoop X) (walls ignored : Set X)
    (A : CompactCutIsotopy Γ C) (localMotion : ℕ → σ → CompactCutIsotopy Γ C)
    (region : σ → ℕ → Set (OrbitSurface Γ)) (component : ι → σ)
    (hClosed : ∀ j k, IsClosed (region j k)) (hAnti : ∀ j, Antitone (region j))
    (hDisj : ∀ k, (univ : Set σ).PairwiseDisjoint (fun j => region j k))
    (hFixed : ∀ k j t x, x ∉ region j k → (localMotion k j).map t x = x)
    (hLimit : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) = walls ∪ ignored)
    (tTrace : ι → StraighteningTrace) (frame : ι → SL(2, ℝ)) (deck : ι → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (tTrace i).coordinatePoint r s) =
        frame i • (tTrace i).coordinatePoint r (s + (tTrace i).initialCurve.displacement))
    (hProj : ∀ i (t : unitInterval),
      π (frame i • (tTrace i).initialPoint t.val) = ((f i).map t).val)
    (terminal : ℕ → ι → LiftedCurve) (hModel : ∀ k i, (tTrace i).IsTerminalCurve k (terminal k i))
    (hInitial : ∀ i (t : unitInterval),
      A.coverLift (1, frame i • (tTrace i).initialPoint t.val) =
        frame i • (tTrace i).curvePoint (terminal 0 i) t.val)
    (hLocal : ∀ k i (t : unitInterval),
      (localMotion k (component i)).coverLift (1, frame i • (tTrace i).curvePoint (terminal k i) t.val) =
        frame i • (tTrace i).curvePoint (terminal (k + 1) i) t.val)
    (hIn : ∀ k i (t : unitInterval),
      π (frame i • (tTrace i).curvePoint (terminal k i) t.val) ∈ region (component i) k) :
    ComponentwiseCutTerminalMotion f walls ignored := by
  classical
  have hJoint (k : ℕ) : ∃ B : CompactCutIsotopy Γ C,
      (∀ j (p : ℍ), π p ∈ region j k → ∀ t : unitInterval,
        B.coverLift (t,p) = (localMotion k j).coverLift (t,p)) ∧
      ∀ t (x : X), (∀ j, x.val ∉ region j k) → B.restrict t x = x := by
    simpa using exists_joint_cut_isotopy_with_lifts Finset.univ
      (fun j => region j k) (localMotion k) (by simpa using hDisj k) (fun j _ => hFixed k j)
  choose step hStepLift hStepFixed using hJoint
  let E := A.iterate step
  let V (k : ℕ) (j : σ) : Set X := Subtype.val ⁻¹' region j k
  let U (k : ℕ) := ⋃ j, V k j
  have hUAnti : Antitone U := fun a b hab => iUnion_mono fun j => preimage_mono (hAnti j hab)
  have hUClosed (k : ℕ) : IsClosed (U k) :=
    isClosed_iUnion_of_finite fun j => (hClosed j k).preimage continuous_subtype_val
  have hULimit : (⋂ k, U k) = walls ∪ ignored := by
    calc
      (⋂ k, U k) = ⋃ j, ⋂ k, V k j :=
        Set.iInter_iUnion_of_antitone (fun j a b hab => preimage_mono (hAnti j hab))
      _ = walls ∪ ignored := hLimit
  have hUFixed (k : ℕ) (x : X) (hx : x ∉ U k) : (step k).restrict 1 x = x :=
    hStepFixed k 1 x fun j hj => hx (mem_iUnion.mpr ⟨j,hj⟩)
  have hEnd (k : ℕ) (i : ι) (t : unitInterval) :
      (E k).coverLift (1, frame i • (tTrace i).initialPoint t.val) =
        frame i • (tTrace i).curvePoint (terminal k i) t.val := by
    apply A.iterated_lift_endpoint step _
      (fun k => frame i • (tTrace i).curvePoint (terminal k i) t.val) (hInitial i t)
    intro k
    rw [hStepLift k (component i) _ (hIn k i t) 1, hLocal k i t]
  refine ⟨E,U,hUAnti,hUClosed,hULimit,?_,tTrace,frame,deck,terminal,hDeck,hProj,hModel,hEnd,?_⟩
  · intro n k hk x hx
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      rw [← ih]
      apply ((E k).restrict 1).injective
      rw [Homeomorph.apply_symm_apply]
      apply ((step k).restrict 1).injective
      rw [hUFixed k x (fun hx' => hx (hUAnti hnk hx'))]
      have he := ((E (k + 1)).restrict 1).apply_symm_apply x
      exact he
  · intro k i t
    let x := (E k).restrict 1 ((f i).map t)
    have hProjected := (E k).coverLift_projected 1 (frame i • (tTrace i).initialPoint t.val)
    rw [hEnd, hProj, show ((1 : unitInterval) : ℝ) = 1 from rfl] at hProjected
    refine ⟨x, mem_iUnion.mpr ⟨component i, ?_⟩, hProjected.symm⟩
    change (E k).map 1 ((f i).map t).val ∈ region (component i) k
    rw [← hProjected]
    exact hIn k i t

end WP.Spectral.RelativeGeodesic
