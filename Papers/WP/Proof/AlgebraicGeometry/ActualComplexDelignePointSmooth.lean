import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointParameter

/-! The finite reduced zero scheme always meets the smooth locus
of the curve. The assertion holds even for reducible curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

attribute [local instance] Split.Divisor.finite Split.Divisor.reduced
  Split.Divisor.closed Split.Divisor.lft

variable (B : Split.Divisor F d) (y : B.Z)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
local notation "pt" => Split.point q B.f y
local notation "res" => openCoefficientRestriction

open ActualRelativeCanonicalModuleFrame

set_option maxHeartbeats 1500000 in
-- The affine parameter comparison passes through localization and two open immersions.
theorem smooth_point (hj : B.f y ∈ dom j) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X) (_ : IsOpenImmersion i) (w : Y),
      i w = B.f y ∧ SmoothOfRelativeDimension 1 (i ≫ q) := by
  let _ : IsProper q := F.prestable.proper
  obtain ⟨V,hV,hz,hd,hv,hrg,hke⟩ := parameter B y hj
  let D := Γ(X,V)
  let _ : Algebra ℂ D := (affineGroundConstants q V).hom.toAlgebra
  have hc : hV.fromSpec ≫ q = Spec.algebraMap ℂ D := by
    change hV.fromSpec ≫ q = Spec.map (affineGroundConstants q V)
    rw [← specPreimage_affineGroundConstants hV, Spec.map_preimage]
  let _ : LocallyOfFiniteType (Spec.algebraMap ℂ D) := by rw [← hc]; infer_instance
  let _ : Algebra.FiniteType ℂ D := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap ℂ D))))
  let x := hV.primeIdealOf ⟨B.f y,hz⟩
  have hx : hV.fromSpec x = B.f y := hV.fromSpec_primeIdealOf _
  have hm : x.asIdeal.IsMaximal := by
    let _ : IsClosedImmersion (pt) := isClosedImmersion_of_comp_eq_id q (pt)
      (Split.point_ground q B.f y)
    have hcl : IsClosed ({B.f y} : Set X) := by
      rw [← Split.point_value q B.f y p₀,← Set.image_singleton]
      exact (pt).isClosedEmbedding.isClosedMap _ isClosed_singleton
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp
    have he : hV.fromSpec ⁻¹' {B.f y} = {x} := by
      ext a
      change hV.fromSpec a = B.f y ↔ a = x
      rw [← hx,hV.fromSpec.isOpenEmbedding.injective.eq_iff]
    rw [← he]
    exact hcl.preimage hV.fromSpec.continuous
  have hy : x.asIdeal = RingHom.ker ((pt).app V).hom := by
    ext a
    apply not_iff_not.mp
    rw [← Split.point_open F (pt) a,Split.point_value]
    change x ∈ PrimeSpectrum.basicOpen a ↔ B.f y ∈ (X).basicOpen a
    rw [← hV.fromSpec_preimage_basicOpen]
    change hV.fromSpec x ∈ (X).basicOpen a ↔ _
    rw [hx]
  obtain ⟨a,ha,he⟩ := Split.parameter_smooth_open (K := ℂ) x.asIdeal _ hrg.ne_zero
    (hy.trans hke)
  let L := Localization.Away a
  let b := Spec.algebraMap D L
  have : IsOpenImmersion b := IsOpenImmersion.of_isLocalization a
  have hmem : x ∈ Set.range b := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap D L))
    rw [PrimeSpectrum.localization_away_comap_range L a]
    exact ha
  obtain ⟨z,hz'⟩ := hmem
  have hb : (b ≫ hV.fromSpec) ≫ q = Spec.algebraMap ℂ L := by
    rw [Category.assoc,hc]
    unfold b Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq ℂ D L).symm)
  exact ⟨_,b ≫ hV.fromSpec,inferInstance,z,by rw [Scheme.Hom.comp_apply,hz']; exact hx,
    hb.symm ▸ he⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
