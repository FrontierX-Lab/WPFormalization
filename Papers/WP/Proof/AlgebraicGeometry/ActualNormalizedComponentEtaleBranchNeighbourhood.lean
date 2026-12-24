import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationNodeConductorChart
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNormalizedAdjunction

/-! At a point of the actual normalized component over a genuine
original node, the original affine étale node has a true affine open
branch neighborhood over that same normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))
  (A : Type) [CommRing A] [_root_.IsReduced A] [IsNoetherianRing A]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]

private abbrev C (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev jN := Sigma.ι (C e) j ≫ (E q e).inv
private abbrev chart := Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i
private abbrev b (r : Bool) :=
  actualEtaleNodePolynomialBranchMap K T r ≫
    actualGenericNormalization_nodeChartToGlobal (K := K) A i T

private theorem component_over :
    jN q e j ≫ f (X := X) = v e j := by
  let E₀ := E q e
  have hE : E₀.hom ≫ actualReducedCurveComponentNormalizationMap e = f (X := X) :=
    actualGenericStalkNormalization_componentsIso_over e q
  change (Sigma.ι (C e) j ≫ E₀.inv) ≫ f (X := X) = _
  rw [← hE, Category.assoc, Iso.inv_hom_id_assoc]
  exact Sigma.ι_comp_desc _ _

omit [CharZero K] in
private theorem b_etale (r : Bool) : Etale (b (K := K) A i T r) := by
  let H := actualGenericNormalization_nodeChart_isPullback (K := K) A i T
  let _ : IsOpenImmersion (actualEtaleNodePolynomialBranchMap K T r) :=
    actualEtaleNodePolynomialBranch_isOpenImmersion K T r
  let _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have h : Etale (chart A i T) := inferInstance
  let _ : Etale (actualGenericNormalization_nodeChartToGlobal (K := K) A i T) :=
    MorphismProperty.of_isPullback (P := @Etale) H.flip h
  infer_instance

/-- A true affine open of the genuine original normalized polynomial
branch and its exact étale morphism to the chosen normalized component. -/
structure ActualNormalizedComponentEtaleBranchNeighbourhood (x : C e j) where
  branch : Bool
  openBranch : (Spec (CommRingCat.of (actualEtaleNodePolynomialBranchRing K T branch))).affineOpens
  toComponent : openBranch.val.toScheme ⟶ C e j
  toComponent_etale : Etale toComponent
  point : openBranch.val.toScheme
  point_eq : toComponent point = x
  normalization_eq : toComponent ≫ jN q e j = openBranch.val.ι ≫ b (K := K) A i T branch

set_option maxHeartbeats 1200000 in
-- Evaluate the genuine branch normalization and the actual chosen component projection.
/-- The actual affine branch neighborhood retains the literal chart
map through the original node and the original affine curve. -/
theorem actualNormalizedComponentEtaleBranchNeighbourhood_over
    {x : C e j} (L : ActualNormalizedComponentEtaleBranchNeighbourhood q e j A i T x) :
    let _ := actualEtaleNodeBranchChartAlgebra K T L.branch
    L.toComponent ≫ v e j =
      L.openBranch.val.ι ≫ Spec.map (CommRingCat.ofHom
        (algebraMap T (actualEtaleNodePolynomialBranchRing K T L.branch))) ≫ chart A i T := by
  let _ := actualEtaleNodeBranchChartAlgebra K T L.branch
  let W := actualEtaleNodePolynomialBranchRing K T L.branch
  let B := T ⊗[CoordinateRing K] BranchProduct K
  let a := actualGenericNormalization_nodeChartToGlobal (K := K) A i T
  let b₀ := actualEtaleNodePolynomialBranchMap K T L.branch
  let p := Spec.map (CommRingCat.ofHom (algebraMap T B))
  let r := Spec.map (CommRingCat.ofHom (algebraMap T W))
  have ha : a ≫ f (X := X) = p ≫ chart A i T :=
    (actualGenericNormalization_nodeChart_isPullback (K := K) A i T).w
  have hb : b₀ ≫ p = r := actualEtaleNodePolynomialBranchMap_comp_chartProjection K T L.branch
  rw [← component_over q e j, ← Category.assoc, L.normalization_eq]
  change (L.openBranch.val.ι ≫ b₀ ≫ a) ≫ f (X := X) = L.openBranch.val.ι ≫ r ≫ chart A i T
  rw [Category.assoc, Category.assoc, ha, ← Category.assoc b₀ p, hb]

set_option maxHeartbeats 1650000 in
-- Lift the original affine branch inside the prescribed inverse-image component open.
/-- The actual affine étale branch neighborhood can be chosen inside
a prescribed open of the original normalized component. -/
theorem exists_actualNormalizedComponentEtaleBranchNeighbourhood_inOpen
    (x : C e j) (y : Spec (CommRingCat.of T)) (h : v e j x = chart A i T y)
    (U : (C e j).Opens) (hx : x ∈ U) :
    ∃ L : ActualNormalizedComponentEtaleBranchNeighbourhood q e j A i T x,
      Set.range L.toComponent ⊆ U := by
  have h₀ : f (X := X) (jN q e j x) = chart A i T y := by
    change (jN q e j ≫ f (X := X)) x = _
    rw [component_over]
    exact h
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback
    (actualGenericNormalization_nodeChart_isPullback (K := K) A i T) (jN q e j x) y h₀
  obtain ⟨r, w, hw⟩ := actualEtaleNodePolynomialBranch_cover K T z
  let a := jN q e j
  let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (Sigma.ι (C e) j ≫ (E q e).inv))
  let V := b (K := K) A i T r ⁻¹ᵁ a ''ᵁ U
  have hV : w ∈ V := by
    change b (K := K) A i T r w ∈ a '' (U : Set (C e j))
    refine ⟨x, hx, ?_⟩
    change a x = actualGenericNormalization_nodeChartToGlobal (K := K) A i T
      (actualEtaleNodePolynomialBranchMap K T r w)
    rw [hw, hz]
  obtain ⟨W, hW, hPt, hSub⟩ := exists_isAffineOpen_mem_and_subset hV
  have hRange : Set.range (W.ι ≫ b (K := K) A i T r) ⊆ Set.range a := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨z, _, hz⟩ := hSub u.property
    exact ⟨z, hz⟩
  let g := IsOpenImmersion.lift a (W.ι ≫ b (K := K) A i T r) hRange
  have hg : g ≫ a = W.ι ≫ b (K := K) A i T r := IsOpenImmersion.lift_fac _ _ _
  let _ : Etale (b (K := K) A i T r) := b_etale (K := K) A i T r
  let _ : Etale (g ≫ a) := hg ▸ inferInstanceAs (Etale (W.ι ≫ b (K := K) A i T r))
  let x₀ : W.toScheme := ⟨w, hPt⟩
  have hPtEq : g x₀ = x := by
    apply a.isOpenEmbedding.injective
    change (g ≫ a) x₀ = a x
    rw [hg]
    exact (show b (K := K) A i T r w = a x from
      (congrArg (actualGenericNormalization_nodeChartToGlobal (K := K) A i T) hw).trans hz)
  refine ⟨⟨r, ⟨W, hW⟩, g, Etale.of_comp g a, x₀, hPtEq, hg⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨w₀, hw₀, hw₁⟩ := hSub z.property
  have hEq : w₀ = g z := a.isOpenEmbedding.injective (hw₁.trans
    (congrArg (fun h : W.toScheme ⟶ _ ↦ h z) hg).symm)
  exact hEq ▸ hw₀

set_option maxHeartbeats 1650000 in
-- Use the true Cartesian normalization and lift inside the actual clopen component containing the point.
/-- Above any chosen point of the genuine original affine étale chart
there is such a true affine open branch neighborhood on the normalized
component, preserving the exact global normalization projection. -/
theorem exists_actualNormalizedComponentEtaleBranchNeighbourhood
    (x : C e j) (y : Spec (CommRingCat.of T)) (h : v e j x = chart A i T y) :
    Nonempty (ActualNormalizedComponentEtaleBranchNeighbourhood q e j A i T x) := by
  obtain ⟨L, _⟩ := exists_actualNormalizedComponentEtaleBranchNeighbourhood_inOpen
    q e j A i T x y h ⊤ (TopologicalSpace.Opens.mem_top x)
  exact ⟨L⟩

end WP.AlgebraicGeometry.MarkedCurves
