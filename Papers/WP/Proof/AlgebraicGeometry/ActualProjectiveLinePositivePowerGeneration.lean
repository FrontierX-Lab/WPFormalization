import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerLine

/-! Actual global section gluing in the original projective-line frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev M (d : ℕ) := actualProjectiveLinePositivePower K d
private abbrev S (d : ℕ) : AdditiveSheaves (X K) :=
  (SheafOfModules.toSheaf (X K).ringCatSheaf).obj (M K d)

private theorem hW (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev res {U V : (X K).Opens} (h : V ≤ U) : Γ(X K, U) →+* Γ(X K, V) :=
  ((X K).presheaf.map (homOfLE h).op).hom

private theorem res_trans {U V A : (X K).Opens} (h : V ≤ U) (j : A ≤ V) (s : Γ(X K, U)) :
    res K j (res K h s) = res K (j.trans h) s := by
  change (X K).presheaf.map (homOfLE j).op ((X K).presheaf.map (homOfLE h).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem res_refl {U : (X K).Opens} (a : Γ(X K, U)) :
    res K (le_refl U) a = a := by
  change (X K).presheaf.map ((𝟙 U).op) a = a
  simp

private abbrev coords (d : ℕ) (i : Bool) {U : (X K).Opens} (h : U ≤ O K i) :=
  actualOpenFrameSections (actualProjectiveLinePositivePower_chartFrame K d i) h

set_option maxHeartbeats 370000 in
-- The original glued sheaf components and frame projections are read on the Laurent overlap.
private theorem frame_transition (d : ℕ) (s : Γ(M K d, W K)) :
    coords K d true (hW K true) s =
      linePositivePowerTransition K d * coords K d false (hW K false) s := by
  have h := s.property true false
  let m : W K ≤ W K ⊓ (O K true ⊓ O K false) := le_inf le_rfl (le_inf (hW K true) (hW K false))
  change res K (inf_le_inf_left (W K) inf_le_left) (s.val true) =
    res K (inf_le_right : W K ⊓ (O K true ⊓ O K false) ≤ O K true ⊓ O K false)
      (linePositivePowerTransitionFamily K d true false) *
      res K (inf_le_inf_left (W K) inf_le_right) (s.val false) at h
  have h' := congrArg (res K m) h
  simp only [map_mul, res_trans, linePositivePowerTransitionFamily_true_false, res_refl] at h'
  exact h'

private theorem frame_restriction (d : ℕ) (i : Bool) (x : Γ(X K, O K i)) :
    coords K d i (hW K i)
      (((M K d).val.map (homOfLE (hW K i)).op).hom ((coords K d i le_rfl).symm x)) =
      res K (hW K i) x := by
  have h := actualOpenFrameSections_restrict (actualProjectiveLinePositivePower_chartFrame K d i)
    le_rfl (hW K i) ((coords K d i le_rfl).symm x)
  simpa only [LinearEquiv.apply_symm_apply] using h

set_option maxHeartbeats 525000 in
-- Compare the original restrictions and the actual additive sheaf maps.
/-- Matching Laurent coefficients glue to a global section of the original line,
with the prescribed coordinates on the original affine charts. -/
theorem actualProjectiveLinePositivePower_exists_globalSection (d : ℕ)
    (a : ∀ i, Γ(X K, O K i))
    (h : res K (hW K true) (a true) =
      linePositivePowerTransition K d * res K (hW K false) (a false)) :
    ∃ s : Γ(M K d, (⊤ : (X K).Opens)), ∀ i,
      coords K d i le_rfl (((M K d).val.map (homOfLE le_top).op).hom s) = a i := by
  let F := S K d
  let v (i : Bool) : F.obj.obj (op (O K i)) := (coords K d i le_rfl).symm (a i)
  have hc : abRes F (hW K true) (v true) = abRes F (hW K false) (v false) := by
    apply (coords K d true (hW K true)).injective
    change coords K d true (hW K true)
      (((M K d).val.map (homOfLE (hW K true)).op).hom ((coords K d true le_rfl).symm (a true))) =
      coords K d true (hW K true)
        (((M K d).val.map (homOfLE (hW K false)).op).hom ((coords K d false le_rfl).symm (a false)))
    rw [frame_restriction, frame_transition, frame_restriction]
    exact h
  have hCompat (V : (X K).Opens) (hV : V = W K) (h₀ : V ≤ O K false) (h₁ : V ≤ O K true) :
      abRes F h₀ (v false) = abRes F h₁ (v true) := by
    subst V
    exact hc.symm
  have hp : TopCat.Presheaf.IsCompatible F.obj (O K) v := by
    intro i j
    cases i <;> cases j
    · exact congrArg (fun k => F.obj.map k (v false)) (Subsingleton.elim _ _)
    · exact hCompat _ (lineOverlap_range K).symm inf_le_left inf_le_right
    · have hU := (inf_comm (O K true) (O K false)).trans (lineOverlap_range K).symm
      exact (hCompat _ hU inf_le_right inf_le_left).symm
    · exact congrArg (fun k => F.obj.map k (v true)) (Subsingleton.elim _ _)
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' F (O K) ⊤
    (fun _ => homOfLE le_top) (le_of_eq (lineTwoChartCover K).iSup_opensRange.symm) v hp
  refine ⟨s, fun i => ?_⟩
  change coords K d i le_rfl (abRes F le_top s) = a i
  have hsi : abRes F le_top s = v i := hs i
  rw [hsi]
  exact (coords K d i le_rfl).apply_symm_apply (a i)

end WP.AlgebraicGeometry.ProjectiveH1
