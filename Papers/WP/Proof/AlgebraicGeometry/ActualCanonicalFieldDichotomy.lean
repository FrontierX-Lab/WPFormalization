import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFieldOffComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedComponentCollapse
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableCurve

/-! The fieldwise alternative for the canonical contraction with a single marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K] [CharZero K]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev c := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev y := Spec.algebraMap K K
private abbrev G := cartesianStableFamily F (y (K := K))
private abbrev X := (G F).prestable.curve
private abbrev q := (G F).prestable.projection
private abbrev t := pullback.fst (p F) (y (K := K))
private abbrev σ := (G F).prestable.marks
private abbrev xMark := σ F 0 (IsLocalRing.closedPoint K)

private abbrev noMarks : Fin 0 → (Spec (CommRingCat.of K) ⟶ X F) := Fin.elim0
private abbrev ν (Z : IrreducibleComponent (X F)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent Z) ≫
    actualReducedCurveComponentι Z

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6700000 in
-- Evaluate the normalized degree and the generated sections on the same field fibre.
private theorem exceptional {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F))
    (j : Fin (n + 1)) (hm : xMark F ∈ (e j).val)
    (hg : Module.finrank K (nativeStructureCohomology (ν F (e j) ≫ q F) 1) = 0)
    (hb :
      letI : IsReduced (X F) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (X F) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F) e (noMarks F) j) = 2) :
    ActualMarkedComponentCollapse (t F ≫ c F D h) (xMark F) := by
  let _ : IsProper (q F) := (F.prestable.geometricFibres K y).proper
  obtain ⟨b, ⟨hu, _⟩, _⟩ := actualForgetOnlyMarkCanonical_globalComparison_badFibreImage
    F (O F D) D.frame y e j D.covers (fun i => (D.opens i).property) h hg hb
  have hcomp : c F D h ≫ (a F D).imageι =
      actualForgetOnlyMarkCanonical_globalComparison F (O F D) D.frame
        D.covers (fun i => (D.opens i).property) h :=
    (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
      (O F D) D.frame D.covers (fun i => (D.opens i).property) h).2.2.1
  have eq : ν F (e j) ≫ t F ≫ c F D h = (ν F (e j) ≫ q F) ≫ b := by
    apply (cancel_mono (a F D).imageι).mp
    rw [Category.assoc (ν F (e j)) (t F ≫ c F D h), Category.assoc (t F) (c F D h),
      hcomp, Category.assoc (ν F (e j) ≫ q F) b,
      ← Category.assoc (ν F (e j)) (t F)]
    exact hu.symm
  have hr : Set.range (ν F (e j)) = (e j).val := by
    let i := actualReducedCurveComponentι (e j)
    let d := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
    let _ : Surjective d := actualIntegralSchemeNormalizationMap_surjective (i ≫ q F)
    change Set.range (i ∘ d) = _
    rw [Set.range_comp, d.surjective.range_eq, Set.image_univ]
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have same (x : X F) (hx : x ∈ (e j).val) :
      (t F ≫ c F D h) x = b (IsLocalRing.closedPoint K) := by
    rw [← hr] at hx
    obtain ⟨u, rfl⟩ := hx
    change (ν F (e j) ≫ t F ≫ c F D h) u = _
    rw [eq]
    exact congrArg b (Subsingleton.elim _ _)
  refine ⟨e j, hm, ?_⟩
  intro x z
  constructor
  · intro he
    by_cases hx : x ∈ (e j).val
    · by_cases hz : z ∈ (e j).val
      · exact Or.inr ⟨hx, hz⟩
      · exact Or.inl (actualCanonicalField_off_marked_component F D h e j hm z x hz he.symm).symm
    · exact Or.inl (actualCanonicalField_off_marked_component F D h e j hm x z hx he)
  · rintro (rfl | ⟨hx, hz⟩)
    · rfl
    · exact (same x hx).trans (same z hz).symm

set_option maxRecDepth 6200 in
set_option maxHeartbeats 7200000 in
-- Identify the component enumeration with the fibre over the identity of the ground field.
/-- Over an algebraically closed field the canonical image map either is an
isomorphism or identifies exactly the points on a component carrying the mark. -/
theorem actualCanonicalField_dichotomy :
    IsIso (c F D h) ∨
      ActualMarkedComponentCollapse (c F D h)
        (F.prestable.marks 0 (IsLocalRing.closedPoint K)) := by
  let Q := F.prestable.geometricFibres K y
  let _ : IsReduced (X F) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (X F) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F) := Q.proper
  let _ : ConnectedSpace ↥(X F) := actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
  let _ : Finite (MarkedFamilyIso (q F) (q F) (σ F) (σ F)) := F.stable K y
  obtain ⟨n, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  have hy : y (K := K) = 𝟙 _ := by
    rw [y, Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  by_cases hpos : ActualNodalMarkedNumericalStability (q F) e (noMarks F)
  · left
    have hfin := finite_actualNumericallyStableNodalMarkedAutomorphisms (q F) e (noMarks F)
      (fun i => Fin.elim0 i) Q.nodal Q.dimension.le hpos
    refine actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStable F D h ?_
    unfold noMarks X q G at hfin
    rw [hy] at hfin
    exact hfin
  right
  unfold ActualNodalMarkedNumericalStability at hpos
  obtain ⟨j, hj⟩ := not_forall.mp hpos
  let Z : IrreducibleComponent (X F) := ⟨irreducibleComponent (xMark F),
    irreducibleComponent_mem_irreducibleComponents (xMark F)⟩
  have hs := (actualStableFieldMark_lift_on_normalizedComponent (G F) 0 Z
    mem_irreducibleComponent).2
  rcases actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark (q F) e j (σ F)
      (G F).prestable.section_eq Q.nodal Q.dimension.le hs h Q.genus with hp | ⟨hg, hb, hm⟩
  · exact (hj hp).elim
  have hg' : Module.finrank K (nativeStructureCohomology (ν F (e j) ≫ q F) 1) = 0 := by
    unfold ν
    rw [Category.assoc]
    exact hg
  have hE := exceptional F D h e j hm hg' hb
  let _ : IsIso (y (K := K)) := by rw [hy]; infer_instance
  let _ : IsIso (t F) := by unfold t; infer_instance
  have ht : t F (xMark F) = F.prestable.marks 0 (IsLocalRing.closedPoint K) := by
    have he : σ F 0 ≫ t F = y ≫ F.prestable.marks 0 :=
      cartesianMarks_fst (p F) y F.prestable.marks F.prestable.section_eq 0
    exact congrArg (fun f : Spec (CommRingCat.of K) ⟶ F.prestable.curve =>
      f (IsLocalRing.closedPoint K)) (he.trans (by rw [hy, Category.id_comp]))
  rw [← ht]
  exact hE.transport (t F) (𝟙 _) (c F D h) (Category.comp_id _)

end WP.AlgebraicGeometry.MarkedCurves
