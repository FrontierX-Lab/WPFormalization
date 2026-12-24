import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphWaists
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawIncidence
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes

/-! Read the exact originating primitive word from the native ordered cut. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge GraphSeam

/-- The chosen native representative lifts to an actual translate of the
same original PSL axis, preserving the ordinary physical cut index. -/
theorem original_prescribed_native_reference_waist_lift
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] {r : ℕ} (a : Fin r → PSLAxis Γ) (e : Fin r) :
    ∃ d : Deck Γ, range (nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l a e)).axis =
      (fun z : ℍ => (d : PSL2) • z) '' range (a e).axis := by
  obtain ⟨g, hg⟩ := prescribedNativeTuple_lift_range Γ l a e
  let k := l.equivalence g
  let A := nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l a e)
  have h : (fun z : ℍ => (k : PSL2) • z) '' range A.axis = range (a e).axis := by
    change (fun z : ℍ => (k : PSL2) • z) '' range
      (Classes.representative l.group (prescribedNativeTuple Γ l a e)).axis = _
    have hAct : (fun z : ℍ => (k : PSL2) • z) = fun z => (g : SL(2, ℝ)) • z :=
      funext (lift_action (Deck Γ) l g)
    rw [hAct]
    exact hg
  refine ⟨k⁻¹, ?_⟩
  have he := congrArg (fun T : Set ℍ => (fun z : ℍ => ((k : PSL2)⁻¹) • z) '' T) h
  rw [image_image] at he
  simpa only [Subgroup.coe_inv, inv_smul_smul, image_id'] using he

/-- An actual native inverse sewing recovers the literal designated PSL
primitive of the original ordered cut, up to its own conjugacy and orientation. -/
theorem original_ordered_reference_words_of_actual_native_sewing
    {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
    {R : Fin D.components → CofiniteSurfaceGroup}
    {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
    {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)}
    {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x P ρ τ)
    (q : Fin D.components → PSL2) (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = generated (F.nativeAlgebra q))
    (hPaths : ∀ c d, ∃ w : Word (F.nativeAlgebra q) c d, w.eval = 1)
    (e : Fin r) (g : Deck Γ)
    (hLift : F.placedAxis q (e, 1) = (fun z : ℍ => (g : PSL2) • z) ''
      range (nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l a e)).axis) :
    let v := D.edgeVertex (e, 1)
    let word := q v * prescribedReferenceCuffDeck D x P ρ e 1 * (q v)⁻¹
    ∃ d : Deck Γ, word = (d : PSL2) * ((a e).deck : PSL2) * (d : PSL2)⁻¹ ∨
      word = (d : PSL2) * ((a e).deck : PSL2)⁻¹ * (d : PSL2)⁻¹ := by
  obtain ⟨b, hb⟩ := original_prescribed_native_reference_waist_lift Γ l a e
  have hAxis : F.placedAxis q (e, 1) =
      (fun z : ℍ => (g * b : Deck Γ) • z) '' range (a e).axis := by
    rw [hLift, hb, image_image]
    apply image_congr
    intro z _
    change (g : PSL2) • ((b : PSL2) • z) = ((g : PSL2) * (b : PSL2)) • z
    exact (mul_smul _ _ _).symm
  exact ⟨g * b, F.original_placed_waist_word_conjugate_or_inverse q Γ hDeck hPaths
    e (a e) (g * b) hAxis⟩

end WP.V5.Stage1.DisjointCarriers
