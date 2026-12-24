import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBasedPSLLoopCuffDual
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAlignedTorusStableLetters
import Papers.WP.Proof.Local.GenuineCutModuli.FullRankNativeCutTrivalence
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut

/-! A genuine once-crossing replacement gives original full reference
pants and both literal signed stable letters on the same marked surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CoreSL WP.V5.Local.MarkedReference
open WP.V5.Local.CutTree WP.V5.Spectral.ActualCuspCountProof
open WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n g : ℕ} (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

local notation "m" => pantsDimension g n
local notation "Δ" => l.group
local notation "Γ" => R.val
local notation "C" => actualReferencePantsCut R l P D
local notation "κ" => (C).classes
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "Dᵥ" => cutData Δ κ (C).injective (C).simple (C).disjoint hf β

/-- The given original loop cuff has an actual once-crossing full
replacement. Its new original chart retains all other based axes, and
the two named cut sides use the literal cross-period deck generators. -/
theorem exists_actual_reference_loop_cuff_replacement (e : Fin m)
    (hLoop : (Dᵥ).edgeVertex (e, 0) = (Dᵥ).edgeVertex (e, 1)) :
    ∃ E : ReferencePants R P g, (∀ j, j ≠ e → E.axis j = D.axis j) ∧
      (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton ∧
      (∃ s t : ℝ, (D.axis e).axis s = (E.axis e).axis t) ∧
      ∃ (S : NonseparatingSides (D.sides e)) (T : NonseparatingSides (E.sides e)),
        (S.stableLetter = (E.axis e).deck ∨ S.stableLetter = (E.axis e).deck⁻¹) ∧
        (T.stableLetter = (D.axis e).deck ∨ T.stableLetter = (D.axis e).deck⁻¹) := by
  classical
  obtain ⟨b, s, t, hMeet, hb, hOne, hOther⟩ :=
    exists_actual_based_psl_loop_cuff_dual R l P D hf e hLoop
  let a (j : Fin m) := if j = e then b else D.axis j
  have ha₀ : a e = b := by simp [a]
  have ha₁ (j : Fin m) (hj : j ≠ e) : a j = D.axis j := by simp [a, hj]
  have hSimple (j : Fin m) :
      InjOn (projection Γ ∘ (a j).axis) (Ico 0 (a j).period) := by
    by_cases h : j = e
    · subst j
      exact ha₀.symm ▸ hb
    · exact (ha₁ j h).symm ▸ D.simple j
  have hDis (j k : Fin m) (hjk : j ≠ k) : Disjoint (curveTrace (a j)) (curveTrace (a k)) := by
    by_cases hj : j = e
    · subst j
      rw [ha₀, ha₁ k hjk.symm]
      exact hOther k hjk.symm
    · by_cases hk : k = e
      · subst k
        rw [ha₁ j hj, ha₀]
        exact (hOther j hj).symm
      · rw [ha₁ j hj, ha₁ k hk]
        exact D.disjoint j k hjk
  let hCut : IsSimpleCut Γ a := ⟨hSimple,hDis⟩
  let κ' := prescribedNativeTuple Γ l a
  have hK := prescribedNativeTuple_simple_disjoint Γ l a hCut
  have hGenus := actual_reference_geometricGenus R l hf P D
  have hPants := actual_full_rank_native_cut_trivalent Δ κ' hK.1 hK.2.1 hK.2.2 hf β
    hGenus D.stable rfl
  obtain ⟨E, hE⟩ := exists_original_reference_pants_of_trivalent_cut R l P hf a hCut D hPants
  have hNew : E.axis e = b := (congrFun hE e).trans ha₀
  have hNewMeet : (D.axis e).axis s = (E.axis e).axis t := by rwa [hNew]
  have hNewOnce : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton := by rwa [hNew]
  obtain ⟨S, T, hS, hT⟩ := actual_aligned_once_crossing_stable_letters (D.sides e) (E.sides e)
    (D.simple e) (E.simple e) hNewOnce s t hNewMeet
  exact ⟨E, fun j hj => (congrFun hE j).trans (ha₁ j hj), hNewOnce, ⟨s,t,hNewMeet⟩,S,T,hS,hT⟩

end WP.V5.BoundaryRelabelProposal
