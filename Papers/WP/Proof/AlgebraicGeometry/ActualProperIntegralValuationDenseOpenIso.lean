import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! A common dense open of actual normalized proper curves extends to an
isomorphism over the original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] specializationOrder

set_option maxHeartbeats 1600000 in
-- Compare both maps from the actual function field before applying rational-map equality.
private theorem mem_rationalDomain_of_valuationStalk {X Y S : Scheme.{0}}
    [IsIntegral X] [S.IsSeparated] (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qY]
    (f : X.PartialMap Y) (hOver : f.hom ≫ qY = f.domain.ι ≫ qX)
    (z : X) [ValuationRing (X.presheaf.stalk z)] : z ∈ f.toRationalMap.domain := by
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let k := genericPoint X
  let j := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField))
  have hk : k ∈ f.domain :=
    (genericPoint_specializes _).mem_open f.domain.2 f.dense_domain.nonempty.choose_spec
  have hj : j ≫ X.fromSpecStalk z = X.fromSpecStalk k :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes z)
  have hGeneric : f.fromFunctionField ≫ qY = X.fromSpecStalk k ≫ qX := by
    change (f.domain.fromSpecStalkOfMem k hk ≫ f.hom) ≫ qY = _
    rw [Category.assoc, hOver, ← Category.assoc, f.domain.fromSpecStalkOfMem_ι]
  let Q : ValuativeCommSq qY := {
    R := X.presheaf.stalk z
    K := X.functionField
    i₁ := f.fromFunctionField
    i₂ := X.fromSpecStalk z ≫ qX
    commSq := ⟨by rw [← Category.assoc, hj, hGeneric]⟩ }
  have hCriterion : ValuativeCriterion qY := by
    have h : IsProper qY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨g, hg, hgOver⟩ := (hCriterion.existence Q).exists_lift
  change j ≫ g = f.fromFunctionField at hg
  change g ≫ qY = X.fromSpecStalk z ≫ qX at hgOver
  let L := Scheme.PartialMap.ofFromSpecStalk qX qY g hgOver
  have hz : z ∈ L.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk qX qY g hgOver
  have hkL : k ∈ L.domain := (genericPoint_specializes z).mem_open L.domain.2 hz
  have hLocal : L.domain.fromSpecStalkOfMem k hkL = j ≫ L.domain.fromSpecStalkOfMem z hz := by
    apply (cancel_mono L.domain.ι).mp
    rw [L.domain.fromSpecStalkOfMem_ι, Category.assoc, L.domain.fromSpecStalkOfMem_ι, hj]
  have hL : L.fromFunctionField = f.fromFunctionField := by
    change L.domain.fromSpecStalkOfMem k hkL ≫ L.hom = _
    rw [hLocal, Category.assoc]
    have h : L.domain.fromSpecStalkOfMem z hz ≫ L.hom = g :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk qX qY g hgOver
    rw [h, hg]
  have hR : L.toRationalMap = f.toRationalMap := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    simpa only [Scheme.RationalMap.fromFunctionField_toRationalMap] using hL
  exact Scheme.RationalMap.mem_domain.mpr ⟨L, hz, hR⟩

set_option maxHeartbeats 1600000 in
-- Recover the total morphism from its actual rational representative and verify the ground map.
private theorem exists_actualProperExtension_of_valuationStalks {X Y S : Scheme.{0}}
    [IsIntegral X] [S.IsSeparated] (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qY]
    (f : X.PartialMap Y) (hOver : f.hom ≫ qY = f.domain.ι ≫ qX)
    (hv : ∀ x : X, ValuationRing (X.presheaf.stalk x)) :
    ∃ G : X ⟶ Y, f.domain.ι ≫ G = f.hom ∧ G ≫ qY = qX := by
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let H := f.toRationalMap
  have hFull : H.domain = ⊤ := top_unique fun x _ => by
    let : ValuationRing (X.presheaf.stalk x) := hv x
    exact mem_rationalDomain_of_valuationStalk qX qY f hOver x
  let : IsIso H.domain.ι := by
    rw [hFull]
    change IsIso X.topIso.hom
    infer_instance
  let G := inv H.domain.ι ≫ H.toPartialMap.hom
  have hInc : f.domain.ι ≫ inv H.domain.ι = X.homOfLE f.le_domain_toRationalMap := by
    apply (cancel_mono H.domain.ι).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.homOfLE_ι]
  have hExtend : f.domain.ι ≫ G = f.hom := by
    change f.domain.ι ≫ inv H.domain.ι ≫ H.toPartialMap.hom = f.hom
    rw [← Category.assoc, hInc]
    exact f.toPartialMap_toRationalMap_restrict
  let : IsDominant f.domain.ι :=
    ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using f.dense_domain⟩
  refine ⟨G, hExtend, ?_⟩
  apply ext_of_isDominant f.domain.ι
  rw [← Category.assoc, hExtend, hOver]

/-- At a point of an integral Noetherian curve, an integrally closed
original stalk is a valuation ring. -/
theorem actualValuationStalk_of_normalCurve {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    (hDim : topologicalKrullDim X ≤ 1) (x : X)
    (hn : IsIntegrallyClosed (X.presheaf.stalk x)) : ValuationRing (X.presheaf.stalk x) := by
  let A := X.presheaf.stalk x
  have h := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥X))] at h
  let : Ring.KrullDimLE 1 A := krullDimLE_of_coheight_le (WithBot.coe_le_coe.mp (h.trans hDim))
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 4 2).mp
  exact ⟨hn, fun P hP hp => IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hP)⟩

set_option maxHeartbeats 2300000 in
-- Extend both given maps and check their composites on the original dense open immersions.
/-- The prescribed original isomorphism of dense opens extends to the two
proper integral curves, and agrees with the same morphism on that open. -/
theorem exists_actualProperNormalCurveIso_of_denseOpenIso {X Y S : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y] [S.IsSeparated]
    (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qX] [IsProper qY]
    (hDX : topologicalKrullDim X ≤ 1) (hDY : topologicalKrullDim Y ≤ 1)
    (hNX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hNY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : X.Opens) (V : Y.Opens) (hDenseU : Dense (U : Set X)) (hDenseV : Dense (V : Set Y))
    (e : U.toScheme ≅ V.toScheme) (hOver : e.hom ≫ V.ι ≫ qY = U.ι ≫ qX) :
    ∃ E : X ≅ Y, E.hom ≫ qY = qX ∧ U.ι ≫ E.hom = e.hom ≫ V.ι := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from qX]; infer_instance⟩
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let f : X.PartialMap Y := ⟨U, hDenseU, e.hom ≫ V.ι⟩
  let g : Y.PartialMap X := ⟨V, hDenseV, e.inv ≫ U.ι⟩
  have hF : f.hom ≫ qY = f.domain.ι ≫ qX := by simpa only [f, Category.assoc] using hOver
  have hG : g.hom ≫ qX = g.domain.ι ≫ qY := by
    change (e.inv ≫ U.ι) ≫ qX = V.ι ≫ qY
    rw [Category.assoc, ← hOver, Iso.inv_hom_id_assoc]
  obtain ⟨F, hFe, hFg⟩ := exists_actualProperExtension_of_valuationStalks qX qY f hF
    (fun x => actualValuationStalk_of_normalCurve hDX x (hNX x))
  obtain ⟨G, hGe, _⟩ := exists_actualProperExtension_of_valuationStalks qY qX g hG
    (fun y => actualValuationStalk_of_normalCurve hDY y (hNY y))
  change U.ι ≫ F = e.hom ≫ V.ι at hFe
  change V.ι ≫ G = e.inv ≫ U.ι at hGe
  let : IsDominant U.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hDenseU⟩
  let : IsDominant V.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hDenseV⟩
  have hFG : F ≫ G = 𝟙 X := by
    apply ext_of_isDominant U.ι
    rw [← Category.assoc, hFe, Category.assoc, hGe, Iso.hom_inv_id_assoc, Category.comp_id]
  have hGF : G ≫ F = 𝟙 Y := by
    apply ext_of_isDominant V.ι
    rw [← Category.assoc, hGe, Category.assoc, hFe, Iso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨⟨F, G, hFG, hGF⟩, hFg, hFe⟩

end WP.AlgebraicGeometry.MarkedCurves
