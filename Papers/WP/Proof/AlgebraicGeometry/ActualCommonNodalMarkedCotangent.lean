import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalCanonicalMarkSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleMarkedCartesianNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleMarkedConormalSheaf
import Papers.WP.Proof.AlgebraicGeometry.ActualIntrinsicNodeMarkAdjunctionCotangent

/-! The same lifted section compares the original intrinsic cotangent
with the native adjunction at a genuine nodal stabilization chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B : Type} [CommRing B] (u w : B)

local instance intrinsicCotangentCommRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

private abbrev N := intrinsicSymmetricProj (OriginalRing u w) (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))
private abbrev toNode := intrinsicSymmetricProj_toBase (OriginalRing u w) (Module.Dual (OriginalRing u w) (MarkedNodeIdeal u w))
private abbrev π := toNode u w ≫ relativeAffineNodeProjection (u * w)
private abbrev ν := markedNodeIntrinsicProjCanonicalMark u w

private theorem intrinsicNodeMark_section : ν u w ≫ π u w = 𝟙 (Spec (.of B)) := by
  change ν u w ≫ toNode u w ≫ relativeAffineNodeProjection (u * w) = _
  rw [← Category.assoc, markedNodeIntrinsicProjCanonicalMark_over]
  change Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (OriginalRing u w))) = _
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (originalMark u w).commutes))

private theorem intrinsicNodeMark_closed : IsClosedImmersion (ν u w) := by
  let : IsProper (contraction u w) := contraction_isProper_of_incidenceProj u w
  let g := expandedProjection u w
  let : IsSeparated g := inferInstanceAs (IsSeparated (contraction u w ≫ relativeAffineNodeProjection (u * w)))
  let : IsClosedImmersion (expandedMark u w ≫ g) :=
    (expandedMark_section u w).symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of B))))
  let : IsClosedImmersion (expandedMark u w) := IsClosedImmersion.of_comp (expandedMark u w) g
  have h := expandedIntrinsicNodeIso_mark u w
  change IsClosedImmersion (markedNodeIntrinsicProjCanonicalMark u w)
  exact h ▸ inferInstanceAs (IsClosedImmersion (expandedMark u w ≫ (expandedIntrinsicNodeIso u w).hom))

variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] {g n : ℕ}
    (F : StableMarkedCurveFamily Y g n) (k : Fin n)
    (c : F.prestable.curve ⟶ X) (f : X ⟶ Y) (hProj : c ≫ f = F.prestable.projection)
    (v : Spec (CommRingCat.of B) ⟶ Y)
    (D : ActualCommonNodalMarkedProjComparison c f (F.prestable.marks k) u w v)

include hProj D in
/-- The actual stable marking on the whole original family pulls back to
the intrinsic marking cotangent of the same original node comparison. -/
def actualCommonNodalMarkedCotangentIso :
    (Scheme.Modules.pullback v).obj (markedCotangent F k) ≅ conormal (ν u w) := by
  classical
  let p := F.prestable.projection
  let q := D.ground ≫ D.coefficient
  let : Etale v := D.baseEtale
  let : Etale D.left := D.leftEtale
  let : Etale D.right := D.rightEtale
  let : IsClosedImmersion (ν u w) := intrinsicNodeMark_closed u w
  let : LocallyOfFinitePresentation p := F.prestable.lfp
  let : IsLocallyNoetherian F.prestable.curve := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyNoetherian D.Q := LocallyOfFiniteType.isLocallyNoetherian D.left
  have hL : D.left ≫ p = q ≫ v := by
    change D.left ≫ F.prestable.projection = q ≫ v
    rw [← hProj, ← Category.assoc, D.left_cartesian.w, Category.assoc, D.old_over, ← Category.assoc]
  have hR : D.right ≫ π u w = q := by
    rw [show π u w = toNode u w ≫ relativeAffineNodeProjection (u * w) from rfl,
      ← Category.assoc, D.right_cartesian.w, Category.assoc, D.node_over]
  let G := cartesianStableFamily F v
  let μ := G.prestable.marks k
  let l : D.Q ⟶ G.prestable.curve := pullback.lift D.left q hL
  let : Etale (l ≫ pullback.fst p v) :=
    (pullback.lift_fst D.left q hL).symm ▸ inferInstanceAs (Etale D.left)
  let : Etale l := Etale.of_comp l (pullback.fst p v)
  have hμ : D.liftMark ≫ l = μ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, D.left_mark]
      exact (cartesianMarks_fst p v F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, D.lift_ground, D.section_over]
      exact (G.prestable.section_eq k).symm
  let d := actualEtaleMarkedSquare_openCartesian D.right D.liftMark (ν u w) D.right_mark
  let V := d.choose
  let m := d.choose_spec.choose
  have hm := d.choose_spec.choose_spec.1
  have hCart := d.choose_spec.choose_spec.2
  let j := V.ι
  let : IsLocallyNoetherian V.toScheme := inferInstance
  let : IsClosedImmersion m := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    hCart.flip inferInstance
  let : IsClosedImmersion μ := stableMarked_section_isClosedImmersion G k
  let left := j ≫ l
  let right := j ≫ D.right
  let q' := j ≫ q
  let : Etale left := inferInstanceAs (Etale (j ≫ l))
  let : Etale right := inferInstanceAs (Etale (j ≫ D.right))
  have hmQ : m ≫ q' = 𝟙 _ := by
    rw [← Category.assoc, hm, ← Category.assoc, D.lift_ground, D.section_over]
  have hleftOver : left ≫ G.prestable.projection = q' := by
    change (j ≫ l) ≫ pullback.snd p v = _
    rw [Category.assoc, pullback.lift_snd]
  have hrightOver : right ≫ π u w = q' := by
    change (j ≫ D.right) ≫ π u w = _
    rw [Category.assoc, hR]
  have hleftMark : m ≫ left = μ := by
    change m ≫ j ≫ l = _
    rw [← Category.assoc, hm, hμ]
  have hrightMark : m ≫ right = ν u w := by
    change m ≫ j ≫ D.right = _
    rw [← Category.assoc, hm, D.right_mark]
  let α := conormalMap μ m left (𝟙 _) (hleftMark.trans (Category.id_comp _).symm)
  let β := conormalMap (ν u w) m right (𝟙 _) (hrightMark.trans (Category.id_comp _).symm)
  let : IsIso α := actualEtaleMarkedConormal_map_isIso G.prestable.projection q' μ m left
    (G.prestable.section_eq k) hmQ hleftMark hleftOver
  let : IsIso β := actualEtaleMarkedConormal_map_isIso (π u w) q' (ν u w) m right
    (intrinsicNodeMark_section u w) hmQ hrightMark hrightOver
  exact @asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap F v k)
    (stableMarkedCotangent_baseChangeMap_isIso F v k) ≪≫
    ((Scheme.Modules.pullbackId _).app (conormal μ)).symm ≪≫ asIso α ≪≫ (asIso β).symm ≪≫
    (Scheme.Modules.pullbackId _).app (conormal (ν u w))

include hProj D in
/-- On the literal common étale nodal chart, the original stable family
cotangent reads the native adjunction Ext fibre of the actual nodal equation. -/
def actualCommonNodalMarkedCotangentAdjunctionIso :
    letI := expandedMark_originalAdjunctionCoefficientAlgebra u w
    letI := actualUniversalNodeNativeAdjunctionModule B (u * w)
    (Scheme.Modules.pullback v).obj (markedCotangent F k) ≅
      tilde (ModuleCat.of B
        (B ⊗[OriginalRing u w] actualUniversalNodeNativeAdjunction B (u * w))) := by
  letI := expandedMark_originalAdjunctionCoefficientAlgebra u w
  letI := actualUniversalNodeNativeAdjunctionModule B (u * w)
  exact actualCommonNodalMarkedCotangentIso u w F k c f hProj v D ≪≫
    intrinsicNodeMark_oldAdjunctionFibreIso u w

end WP.AlgebraicGeometry.MarkedCurves
