import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceLoopCuffReplacement

/-! A single projected intersection suffices to align the actual reference
lifts and read both original stable generators. -/

noncomputable section
set_option autoImplicit false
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
  {n g : ℕ} {P : PeripheralSystem R.val n} (D E : ReferencePants R P g)
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "m" => pantsDimension g n

include l hf in
/-- Preserve every old and new projected geodesic and choose the new changed
lift through the specified old lift at their unique physical intersection. -/
theorem exists_actual_aligned_geometric_once_crossing_cuff (e : Fin m)
    (hMeet : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Nonempty)
    (hOne : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton) :
    ∃ E' : ReferencePants R P g, (∀ j, curveTrace (E.axis j) = curveTrace (E'.axis j)) ∧
      ∃ (S : NonseparatingSides (D.sides e)) (T : NonseparatingSides (E'.sides e)),
        (S.stableLetter = (E'.axis e).deck ∨ S.stableLetter = (E'.axis e).deck⁻¹) ∧
        (T.stableLetter = (D.axis e).deck ∨ T.stableLetter = (D.axis e).deck⁻¹) := by
  classical
  obtain ⟨p, hp, hq⟩ := hMeet
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hp
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hq
  obtain ⟨d, hd⟩ := (WP.V5.Local.Representation.projection_eq_iff Γ _ _).mp (ht.trans hs.symm)
  let b := signedTranslatedPSLAxis (E.axis e) d false
  have hbProj (u : ℝ) : projection Γ (b.axis u) = projection Γ ((E.axis e).axis u) :=
    WP.V5.Local.Representation.projection_smul Γ d _
  let a (j : Fin m) := if j = e then b else E.axis j
  have ha₀ : a e = b := by simp [a]
  have ha₁ (j : Fin m) (hj : j ≠ e) : a j = E.axis j := by simp [a,hj]
  have haTrace (j : Fin m) : curveTrace (E.axis j) = curveTrace (a j) := by
    by_cases hj : j = e
    · subst j
      rw [ha₀, curveTrace, curveTrace, ← range_comp, ← range_comp]
      exact congrArg range (funext fun u => (hbProj u).symm)
    · rw [ha₁ j hj]
  have hSimple (j : Fin m) :
      InjOn (projection Γ ∘ (a j).axis) (Ico 0 (a j).period) := by
    by_cases hj : j = e
    · subst j
      rw [ha₀]
      intro u hu v hv huv
      apply E.simple e hu hv
      calc
        projection Γ ((E.axis e).axis u) = projection Γ (b.axis u) := (hbProj u).symm
        _ = projection Γ (b.axis v) := huv
        _ = projection Γ ((E.axis e).axis v) := hbProj v
    · rw [ha₁ j hj]
      exact E.simple j
  have hDis (j k : Fin m) (hjk : j ≠ k) : Disjoint (curveTrace (a j)) (curveTrace (a k)) := by
    rw [← haTrace j, ← haTrace k]
    exact E.disjoint j k hjk
  let hCut : IsSimpleCut Γ a := ⟨hSimple,hDis⟩
  let κ := prescribedNativeTuple Γ l a
  have hK := prescribedNativeTuple_simple_disjoint Γ l a hCut
  have hGenus := actual_reference_geometricGenus R l hf P D
  have hPants := actual_full_rank_native_cut_trivalent l.group κ hK.1 hK.2.1 hK.2.2 hf
    (peripheralCuspClassEquiv Γ l P) hGenus D.stable rfl
  obtain ⟨E', hE'⟩ := exists_original_reference_pants_of_trivalent_cut R l P hf a hCut D hPants
  have hTr (j : Fin m) : curveTrace (E.axis j) = curveTrace (E'.axis j) := by
    rw [hE']
    exact haTrace j
  have hbMeet : (D.axis e).axis s = (E'.axis e).axis t := by
    rw [hE', ha₀]
    exact hd.symm
  have hEOne : (curveTrace (D.axis e) ∩ curveTrace (E'.axis e)).Subsingleton := by
    rwa [← hTr e]
  obtain ⟨S, T, hS, hT⟩ :=
    actual_aligned_once_crossing_stable_letters (D.sides e) (E'.sides e)
      (D.simple e) (E'.simple e) hEOne s t hbMeet
  exact ⟨E',hTr,S,T,hS,hT⟩

end WP.V5.BoundaryRelabelProposal
