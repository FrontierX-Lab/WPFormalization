import Papers.WP.Proof.Local.BorderedWP.AuxiliaryFamily
import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeCoreEndCount
import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeLabelledPrimitive
import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeCoherentQuotientMarking
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.FiniteTypeCore
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Local.CosetUnfolding.PhysicalCovolume
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual

/-! The all-zero physical Fricke slice is the same labelled complete
finite-area quotient. Exact end counting rules out any additional funnel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.WeilPetersson WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.V5.Local.Joint FiniteCut

local instance (Γ : SurfaceGroup) : IsCancelSMul (Deck Γ) ℍ :=
  native_free_of_torsionFree (Deck Γ) Γ.property.2

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

private theorem lift_area_univ_eq (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    letI := lift_discrete (Deck Γ) l
    letI := lift_free (Deck Γ) l
    OrbitSurface.area l.group univ = area Γ univ := by
  let := lift_discrete (Deck Γ) l
  let := lift_free (Deck Γ) l
  simpa using (NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet

set_option maxHeartbeats 2200000 in
-- The coherent double and end-count comparison use dependent geometric instances.
/-- All original zero peripheral lengths account for every marked end.
Consequently the convex core exhausts the actual represented half-plane. -/
theorem actual_zero_mixed_core_eq_univ (ρ : MarkedRepresentation P (fun _ => 0)) :
    CoreCover.coreDomain (Deck (markedImage ρ)) = univ := by
  let Γ := markedImage ρ
  let l := surfaceLift Γ
  let m := surfaceLift R.val
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let : DiscreteTopology m.group := lift_discrete (Deck R.val) m
  let : IsCancelSMul m.group ℍ := lift_free (Deck R.val) m
  have hRefFG := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hRefFG
  let : Group.FG (Deck Γ) := Group.fg_of_surjective ρ.val.hom.rangeRestrict_surjective
  have hFG : (Deck Γ).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNC : ¬ IsCyclic (Deck Γ) := by
    intro hCyc
    change IsCyclic ρ.val.hom.range at hCyc
    let := hCyc
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective ρ.val.hom.rangeRestrict
        (fun _ _ h => ρ.property.faithful (congrArg Subtype.val h)))
  let C := CoreCover.coreDomain (Deck Γ)
  let hI := FGCore.core_invariant (Deck Γ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Γ)
  let hConv := CoreCover.coreDomain_convex (Deck Γ)
  obtain ⟨⟨o,ho⟩,hGeo,hArea,_⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hFG hNC
  have hBound := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hFG hNC
  obtain ⟨e⟩ := exists_coherent_quotient_homeomorph_from_mixed_marking ρ m l
  have hRefArea : OrbitSurface.area m.group univ ≠ ⊤ :=
    (lift_area_univ_eq R.val m).trans_ne R.property.2
  have hCount := actual_bordered_end_count_eq_cofinite_of_homeomorph l.group m.group C
    hI hClosed hConv hGeo o ho hBound hArea hRefArea e
  rw [actual_cuspClass_card R.val m P] at hCount
  let Δ := wallEvenSL l.group C o ho
  let F := seamClasses l.group C hI hClosed hConv hGeo o ho hBound
  let : DiscreteTopology Δ := wallEvenSL_discrete l.group C hI hClosed hConv hGeo o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group C hI hClosed hConv hGeo o ho
  have hCuspFinite := finite_finiteCutCuspClasses Δ F o
    (interior_subset_cutOpen l.group C hI hClosed hConv hGeo o ho hBound ho)
    (WP.V5.Stage1.CoreCatalogue.even_finite_area l.group C hI hClosed hConv hGeo o ho hArea)
  rw [pieceGroup_eq l.group C hI hClosed hConv hGeo o ho hBound] at hCuspFinite
  let : Finite (ParabolicCuspClass l.group) := hCuspFinite
  let : Finite (ConnectedComponents (boundary l.group C)) :=
    CompactCoreBoundary.finite_boundary_components_of_boundaryCompact
      l.group C hI hClosed hGeo hBound
  let f (i : Fin n) : ParabolicCuspClass l.group := zeroFrickeClass ρ l ⟨i,rfl⟩
  have hf : Injective f := fun _ _ h =>
    congrArg Subtype.val (zeroFrickeClass_injective ρ l h)
  have hCusp : n ≤ Nat.card (ParabolicCuspClass l.group) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf
  have hZero : Nat.card (ConnectedComponents (boundary l.group C)) = 0 := by omega
  let : IsEmpty (ConnectedComponents (boundary l.group C)) := by
    refine ⟨fun x => ?_⟩
    let : Nonempty (ConnectedComponents (boundary l.group C)) := ⟨x⟩
    exact (Nat.card_pos (α := ConnectedComponents (boundary l.group C))).ne' hZero
  have hFrontier : frontier C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    let q := boundaryProjection l.group C hI hClosed ⟨z,hz⟩
    exact isEmptyElim (q : ConnectedComponents (boundary l.group C))
  exact (frontier_eq_empty_iff.mp hFrontier).resolve_left (by
    intro h
    exact (notMem_empty o) (h ▸ interior_subset ho))

/-- Pure-cusp mixed admissibility is precisely the original complete
admissibility on the same representation. -/
theorem actual_zero_mixedAdmissible_iff (ρ : Representation R) :
    MixedAdmissible P (fun _ => 0) ρ ↔ Admissible P ρ := by
  constructor
  · intro h
    let τ : MarkedRepresentation P (fun _ => 0) := ⟨ρ,h⟩
    have hCore := actual_zero_mixed_core_eq_univ P τ
    change CoreCover.coreDomain ρ.hom.range = univ at hCore
    have hFinite := h.core_finite
    unfold convexCoreArea convexCoreRegion at hFinite
    change area (representationImage R ρ h.discrete h.torsionFree)
      (Representation.projection _ '' CoreCover.coreDomain ρ.hom.range) ≠ ⊤ at hFinite
    rw [hCore, image_univ_of_surjective (Representation.projection_surjective _)] at hFinite
    refine ⟨h.faithful,h.discrete,h.torsionFree,
      ⟨WP.V5.Local.CosetUnfolding.actual_area_ne_zero _,hFinite⟩,?_,h.marking⟩
    intro b
    exact ((h.cusps b).trans (by simp only [true_and])).trans (P.complete b).symm
  · intro h
    obtain ⟨hInt,hFin⟩ := faithful_discrete_representation_core ρ h.faithful h.discrete
    refine ⟨fun _ => le_rfl,h.faithful,h.discrete,h.torsionFree,h.marking,?_,
      fun _ hi => (lt_irrefl (0 : ℝ) hi).elim,fun _ hi => (lt_irrefl (0 : ℝ) hi).elim,
      fun _ hi => (lt_irrefl (0 : ℝ) hi).elim,hInt,hFin⟩
    intro b
    exact ((h.typePreserving b).trans (P.complete b)).trans (by simp only [true_and])


private def quotRepresentationHomeomorph {X : Type*} [TopologicalSpace X]
    {p q : X → Prop} (h : ∀ x, p x ↔ q x) (r : X → X → Prop) :
    Quot (fun x y : {x // p x} => r x.val y.val) ≃ₜ
      Quot (fun x y : {x // q x} => r x.val y.val) where
  toFun := Quot.map (fun x : {x // p x} => ⟨x.val,(h x.val).mp x.property⟩) (fun _ _ hr => hr)
  invFun := Quot.map (fun x : {x // q x} => ⟨x.val,(h x.val).mpr x.property⟩) (fun _ _ hr => hr)
  left_inv := by
    intro x
    induction x using Quot.ind
    rfl
  right_inv := by
    intro x
    induction x using Quot.ind
    rfl
  continuous_toFun := continuous_quot_map
    (f := fun x : {x // p x} => (⟨x.val,(h x.val).mp x.property⟩ : {x // q x}))
    (fun _ _ hr => hr) (continuous_subtype_val.subtype_mk _)
  continuous_invFun := continuous_quot_map
    (f := fun x : {x // q x} => (⟨x.val,(h x.val).mpr x.property⟩ : {x // p x}))
    (fun _ _ hr => hr) (continuous_subtype_val.subtype_mk _)

/-- Both original zero-slice quotient spaces identify homeomorphically
by the identity on their represented holonomy homomorphisms. -/
def actualZeroSliceIdentification : ZeroSliceIdentification P where
  admissible_iff := actual_zero_mixedAdmissible_iff P
  marked := quotRepresentationHomeomorph (actual_zero_mixedAdmissible_iff P) RepresentationConjugate
  marked_rep _ := rfl
  moduli := quotRepresentationHomeomorph (actual_zero_mixedAdmissible_iff P) (fun ρ σ =>
    ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧
      ∃ h : PSL2, ∀ b : Deck R.val, σ.hom b = h⁻¹ * ρ.hom (a b) * h)
  moduli_rep := by
    intro x
    rfl

end WP.V5.Local.BorderedWP
