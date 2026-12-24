import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePositiveCoverFromZeroSections

/-! A genuine rational zero on one original normalized component yields
its affine positive cover in the inherited frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [IsNoetherian X] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hNodal : AtWorstNodal q)
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))
    {ι : Type} (M : X.Modules) (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualNormalizationComponentι q e j ≫
  (actualGenericStalkCoproductMap X).fromNormalization
private abbrev u (i k : ι) : Γ(X, O i ⊓ O k) := actualOpenFrameTransition O F i k
private abbrev V (i : ι) := ν q e j ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u M O F) (ν q e j)

include hNodal in
set_option maxRecDepth 3700 in
set_option maxHeartbeats 4600000 in
-- Read the genuine zero and positive powers in the same pulled frames of this component.
/-- One component's affine positive cover only needs a genuine nonzero
section with a rational zero on that component. -/
theorem actualFramedLine_normalizedComponent_affinePositiveCover_of_rationalZero
    (hO : iSup O = ⊤) (p : Spec (CommRingCat.of K) ⟶ N e j)
    (s : unit (N e j) ⟶ (Scheme.Modules.pullback (ν q e j)).obj M)
    (hs : s ≠ 0) (hz : (Scheme.Modules.pullback p).map s = 0) :
    ∀ x : N e j, ∃ (d : ℕ) (_ : 0 < d)
      (t : actualZariskiLinePowerSections (V q e j O) (v q e j M O F) d),
      x ∈ actualZariskiLinePowerSections_nonvanishing (V q e j O) (v q e j M O F) t ∧
        IsAffineOpen
          (actualZariskiLinePowerSections_nonvanishing (V q e j O) (v q e j M O F) t) := by
  let MN := (Scheme.Modules.pullback (ν q e j)).obj M
  let U := V q e j O
  let A := actualRankOneFrame_pullback O F (ν q e j) (Iso.refl MN) hO
  let w (i k : ι) : Γ(N e j, U i ⊓ U k) := actualOpenFrameTransition U A i k
  have hU : iSup U = ⊤ := (ν q e j).iSup_preimage_eq_top hO
  have hw : w = v q e j M O F :=
    actualRankOneFrame_pullback_transition O F (ν q e j) (Iso.refl MN) hO
  let a := actualFramedDegreeOneSection MN U A hU s
  have ha : a ≠ 0 := actualFramedDegreeOneSection_nonzero MN U A hU s hs
  have he : ((actualZariskiLinePowerSections_nonvanishing U w a : Set (N e j))ᶜ).Nonempty :=
    ⟨p (IsLocalRing.closedPoint K),
      actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero MN U A hU p s hz _⟩
  have hIrr : Set.range (actualReducedCurveComponentι (e j)) ∈ irreducibleComponents X := by
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  have h := actualNodalNormalizedComponent_affinePositiveCover_of_sectionWithZero
    q hNodal (actualReducedCurveComponentι (e j)) hIrr U w hU
    (fun i k => (actualOpenFrameTransition U A i k).isUnit)
    (actualOpenFrameTransition_diagonal U A)
    (fun i k l => actualOpenFrameTransition_cocycle U A i k l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) Nat.one_pos a ha he
  rw [← hw]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
