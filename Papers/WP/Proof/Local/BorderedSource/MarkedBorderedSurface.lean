import Papers.WP.Proof.Local.BorderedSource.MarkedBorderedBoundary
import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCoordinates
import Papers.WP.Proof.Local.BorderedSource.CanonicalCoreCoordinates
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! The actual marked Fricke core, with its genus, punctures, physical lengths
and all the original peripheral generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.CoreCover WP.V5.Local.CoreMarking
open WP.V5.Local.CoreEndsDictionary WP.V5.Stage1 WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral (carrierBoundaryLengths HuangBorderedSurface)
open WP.Geometry.HyperbolicModel.ConvexDomain

universe u v w

private def positiveCuffIndex (a : ℕ) {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    Fin k ≃ {i : Fin (a + k) // 0 < carrierBoundaryLengths a x i} :=
  Equiv.ofBijective (fun i => ⟨Fin.natAdd a i,
    by simpa only [carrierBoundaryLengths, Fin.append_right] using hx i⟩) (by
      constructor
      · intro i j h
        apply Fin.ext
        exact Nat.add_left_cancel (congrArg (fun t => t.val.val) h)
      · rintro ⟨j, hj⟩
        revert hj
        refine Fin.addCases ?_ ?_ j
        · simp [carrierBoundaryLengths]
        · intro i _
          exact ⟨i, rfl⟩)

private theorem core_genus_from_area (D : BorderedGeometry.{0, 0}) (h a k : ℕ)
    (hCusp : D.cusps = a) (hB : D.boundaries = k)
    (hArea : (D.surface.area univ).toReal = 2 * Real.pi * (2 * (h : ℝ) + ((a + k : ℕ) : ℝ) - 2)) :
    D.genus = h := by
  have hEuler : (D.negativeEuler : ℝ) + 2 =
      2 * (D.genus : ℝ) + (D.cusps : ℝ) + (D.boundaries : ℝ) := by exact_mod_cast D.euler_eq
  rw [hCusp, hB] at hEuler
  rw [D.gauss_bonnet, ENNReal.toReal_ofReal (by positivity)] at hArea
  have hNeg := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hArea
  rw [Nat.cast_add] at hNeg
  have heq : (D.genus : ℝ) = h := by linarith only [hNeg, hEuler]
  exact_mod_cast heq

/-- Every marked representation in the given mixed-length slice realizes its own
Huang surface. The same core coordinates recover every labelled deck generator. -/
theorem exists_marked_bordered_surface
    {Ppsi : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    {h a k : ℕ} {hs : WP.Stable h (a + k)} (S : ClassicalWPTypeSource B h (a + k) hs)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths a x)) :
    ∃ N : HuangBorderedSurface.{0, 0} h a k x,
    ∃ C : CoreCoordinateRealization N.model.surface (BorderedWP.markedImage ρ),
    ∀ i : Fin k, SameBoundaryDeckClass N.model.surface
      ((N.model.curves.representative (N.boundary.curve (N.boundaryIndex i))).deck : DeckIsometry)
      (C.coordinate * ρ.val.hom (S.referencePeripheral.generator (Fin.natAdd a i)) *
        C.coordinate⁻¹) := by
  let Γ := BorderedWP.markedImage ρ
  let K := coreDomain Γ.val.group
  let l := CoherentLift.classicalLift (Deck Γ) Γ.property.2
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨hfg, hnc, hFricke⟩ :=
    WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric S (carrierBoundaryLengths a x) ρ
  obtain ⟨⟨o, ho⟩, hg, hA, hProjected⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry Γ.val.group l hfg hnc
  let hi := FGCore.core_invariant Γ.val.group l
  let hclosed := coreDomain_closed Γ.val.group
  let hconv := coreDomain_convex Γ.val.group
  have hF : IsCompact (boundary l.group K) :=
    CompactCoreBoundary.boundary_compact_of_projected_frontier l.group K hi hclosed hProjected
  let D := CoreDoubleSeam.borderedGeometry l.group K hi hclosed hconv hg o ho hF hA
  obtain ⟨hReal, β, label, hβ⟩ := hFricke l
  have hsurf := CoreDoubleSeam.borderedGeometry_surface l.group K hi hclosed hconv hg o ho hF hA
  have hArea : (D.surface.area univ).toReal =
      2 * Real.pi * (2 * (h : ℝ) + ((a + k : ℕ) : ℝ) - 2) := by
    rw [hsurf]
    change (canonicalArea l.group K univ).toReal = _
    change (canonicalArea l.group K univ).toReal = _ at hReal
    exact hReal
  have hCusp : D.cusps = a :=
    (CoreDoubleSeam.borderedGeometry_cusps l.group K hi hclosed hconv hg o ho hF hA).trans
      (actual_cuspClass_card Γ l (markedCuspPeripherals hx ρ))
  let I := {i : Fin (a + k) // 0 < carrierBoundaryLengths a x i}
  let pos := positiveCuffIndex a x hx
  have hCount : D.boundaries = Fintype.card I := by
    rw [CoreDoubleSeam.borderedGeometry_boundaries l.group K hi hclosed hconv hg o ho hF hA,
      Nat.card_congr (nativeBoundaryComponentEquiv Γ l β), Nat.card_fin]
  have hB : D.boundaries = k :=
    hCount.trans ((Fintype.card_congr pos).symm.trans (Fintype.card_fin k))
  have hG := core_genus_from_area D h a k hCusp hB hArea
  let C : CoreCoordinateRealization D.surface Γ := by
    rw [hsurf]
    exact canonicalCoreCoordinates Γ l (NativeQuotient.quotientGeometrySpecification Γ)
      ⟨o, ho⟩ hg hA
  let e := finCongr hCount
  obtain ⟨R, hR⟩ := marked_boundary_realization (D := D) C l hg β e
  let idx := (pos.trans label).trans e.symm
  have hcurve (i) : R.curve (idx i) =
      D.curves.classOf (C.markedAxisEquiv (β.axis (label (pos i)))) := by
    rw [hR]
    exact congrArg (fun j => D.curves.classOf (C.markedAxisEquiv (β.axis j)))
      (e.apply_symm_apply (label (pos i)))
  have hlength (i) : D.curves.length (R.curve (idx i)) = x i := by
    rw [hcurve, (C.marked_axis_class_length_trace D.curves _).1]
    exact (hβ (pos i)).1.trans (Fin.append_right _ _ i)
  refine ⟨⟨D, R, hG, hCusp, idx, hlength⟩, C, ?_⟩
  intro i
  change SameBoundaryDeckClass D.surface
    ((D.curves.representative (R.curve (idx i))).deck : DeckIsometry) _
  rw [hcurve]
  exact marked_axis_same_boundary_deck (D := D) C _ _ (hβ (pos i)).2

end WP.V5.Local.BorderedSource
