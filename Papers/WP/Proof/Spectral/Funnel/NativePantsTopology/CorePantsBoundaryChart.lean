import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.PantsTopologyReduction
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories

/-! The exact native core factory retains the actual finite seam classification;
geometric genus0 is proved from actual class counts/physical area before
extracting the whole boundary-aware standard deletion chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1 WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicCusps

variable (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
  (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
  (hgeo : LocallyGeodesicBoundary K) (o : ℍ) (ho : o ∈ interior K)
  (hB : IsCompact (boundary Gamma K))
  (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤)

theorem actual_core_factory_genus_zero
    (hCusps : Nat.card (ParabolicCuspClass Gamma)=2)
    (hBoundary : Nat.card (BoundaryPrimitiveClass Gamma K)=1)
    (hArea : OrbitSurface.area Gamma (imageDomain Gamma K)=ENNReal.ofReal (2*Real.pi)) :
    let B := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
    B.genus=0 ∧ B.cusps=2 ∧ B.boundaries=1 := by
  let B := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
  have hcu : (B).cusps=2 :=
    (CoreDoubleSeam.borderedGeometry_cusps Gamma K hi hc hconv hgeo o ho hB hf).trans hCusps
  have hbc : Nat.card (ConnectedComponents (boundary Gamma K))=1 :=
    (Nat.card_congr (CompactCoreBoundary.boundaryComponentsEquivPrimitive_of_boundaryCompact
      Gamma K hi hc hgeo hB)).trans hBoundary
  have hbd : (B).boundaries=1 :=
    (CoreDoubleSeam.borderedGeometry_boundaries Gamma K hi hc hconv hgeo o ho hB hf).trans hbc
  have hBA : (B).surface.area univ=ENNReal.ofReal (2*Real.pi) := by
    rw [CoreDoubleSeam.borderedGeometry_surface Gamma K hi hc hconv hgeo o ho hB hf]
    change canonicalArea Gamma K univ=_
    rw [canonicalArea_univ Gamma K hi hc]
    exact hArea
  rw [(B).gauss_bonnet] at hBA
  have hreal : 2*Real.pi*((B).negativeEuler:ℝ)=2*Real.pi :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hBA
  have hn : (B).negativeEuler=1 := by
    have : ((B).negativeEuler:ℝ)=1 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have he := (B).euler_eq
  rw [hn,hcu,hbd] at he
  have hg : B.genus=0 := by omega
  exact ⟨hg,hcu,hbd⟩

theorem actual_core_pants_boundary_chart
    (hCusps : Nat.card (ParabolicCuspClass Gamma)=2)
    (hBoundary : Nat.card (BoundaryPrimitiveClass Gamma K)=1)
    (hArea : OrbitSurface.area Gamma (imageDomain Gamma K)=ENNReal.ofReal (2*Real.pi)) :
    let B := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
    ∃ physical : StandardPantsBoundaryComponent,
    ∃ E : (B).surface.Point ≃ₜ RetainedPants physical,
      (∀ p, p ∈ intrinsicBoundary B ↔ (E p).val ∈ StandardPantsBoundary) ∧
      (WP.External.PantsCluster.HasPantsTopology B ↔ RetainedPantsBoundaryChart physical) := by
  let B := CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf
  obtain ⟨hg,hn,hb⟩ := actual_core_factory_genus_zero Gamma K hi hc hconv hgeo o ho hB hf
    hCusps hBoundary hArea
  let := wallEvenSL_discrete Gamma K hi hc hconv hgeo o ho
  let := wallEvenSL_free Gamma K hi hc hconv hgeo o ho
  let Delta := wallEvenSL Gamma K o ho
  let F := CoreDoubleSeam.seamClasses Gamma K hi hc hconv hgeo o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen Gamma K hi hc hconv hgeo o ho hB ho
  let hS := CoreDoubleSeam.seamClasses_simple Gamma K hi hc hconv hgeo o ho hB
  let hD := CoreDoubleSeam.seamClasses_disjoint Gamma K hi hc hconv hgeo o ho hB
  let hE := CoreCatalogue.even_finite_area Gamma K hi hc hconv hgeo o ho hf
  obtain ⟨physical,E,hphysical⟩ := actual_finitecut_pants_boundary_chart Delta F o hO hE hS hD hg hn hb
  exact ⟨physical,E,hphysical,hasPantsTopology_iff_retainedChart B physical E hphysical⟩

end WP.V5.Spectral.NativePantsBoundaryProof
