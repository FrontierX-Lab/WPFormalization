import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The geometric reference pants alone fix the area calibration of every
actual marked Fricke core, before choosing the quotient WP measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.MarkedReference

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.CoreCover WP.V5.Local.WeilPetersson WP.V5.SignedWPPointGap
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel CompleteFiniteType ConvexDomain

private local instance referenceCoreFree (Γ : SurfaceGroup) : IsCancelSMul Γ.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2

/-- The area of the represented physical convex core is determined by the
actual genus and cusp labels of its reference pants system. -/
theorem actual_reference_pants_marked_convex_core_area {R : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) (st : Stable g n)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    (convexCoreArea (BorderedWP.markedImage ρ)).toReal =
      2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by
  let Γ := BorderedWP.markedImage ρ
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let m := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology m.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul m.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let hΓ := actual_reference_native_finite_area R m
  have hRefFG := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  have hRefNC := deck_not_isCyclic_of_finite_area R.val R.property.2
  let hfg := markedImage_fg_of_reference P L ρ hRefFG
  let hnc := markedImage_noncyclic_of_reference P L ρ hRefNC
  let C := CoreCover.coreDomain (Deck Γ)
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  obtain ⟨e⟩ := exists_coherent_quotient_homeomorph_from_mixed_marking ρ m l
  have hArea := actual_bordered_canonicalArea_eq_cofinite_of_homeomorph l.group m.group C
    (FGCore.core_invariant (Deck Γ) l) (CoreCover.coreDomain_closed (Deck Γ))
    (CoreCover.coreDomain_convex (Deck Γ)) hGeo.2.1 hGeo.1.choose hGeo.1.choose_spec
    (CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc) hGeo.2.2.1 hΓ e
  rw [original_convexCoreArea_eq_lift_canonicalArea Γ l]
  refine hArea.trans ?_
  have hG := actual_reference_geometricGenus R m hΓ P D
  have hN : cuspNumber m.group = n := actual_cuspClass_card R.val m P
  rw [actual_area_genus_cusps m.group hΓ,hG,hN]
  have hSt : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast st
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  ring

end WP.V5.Local.MarkedReference
