import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusOneOpenCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFieldPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularConductorLocus

/-! Reflection of smoothness over arbitrary field extensions in a nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

private theorem smoothAt_of_nodal_pullback {K L : Type} [Field K] [Field L]
    {X Y : Scheme.{0}} {h : Y ⟶ Spec (CommRingCat.of L)} {f : X ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} (u : K →+* L) (e : IsPullback j h f (Spec.map (CommRingCat.ofHom u)))
    [LocallyOfFiniteType h] (hf : AtWorstNodal f) (y : Y) (hy : SmoothAt h y) :
    SmoothAt f (j y) := by
  rcases hf (j y) with hs | hn
  · exact hs
  obtain ⟨c⟩ := hn
  obtain ⟨d⟩ := actualNodeNeighbourhood_of_fieldPullback u e y c
  let : Etale d.toCurve := d.curveEtale
  let : Etale d.toNode := d.nodeEtale
  have hn := (actualEtaleSplitNodeChart_not_smoothAt_iff h d.toCurve d.toNode d.ground_square
    d.point).mpr d.origin_point
  rw [d.curve_point] at hn
  exact (hn hy).elim

private theorem mem_locus_of_smoothAt_residue {X R : Scheme.{0}} (f : X ⟶ R)
    [Flat f] [LocallyOfFinitePresentation f] (s : R) (y : f.fiber s)
    (hy : SmoothAt (f.fiberToSpecResidueField s) y) : f.fiberι s y ∈ f.smoothLocus := by
  let x := f.fiberι s y
  have hx : f x = s := by
    change (f.fiberι s ≫ f) y = _
    rw [Scheme.Hom.fiber_fac, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hs : ((f.fiberToSpecResidueField s).stalkMap y).hom.FormallySmooth := by
    let b := f.fiberToSpecResidueField s
    let : LocallyOfFinitePresentation b :=
      MorphismProperty.pullback_snd f (R.fromSpecResidueField s) inferInstance
    change y ∈ b.smoothLocus
    obtain ⟨U, j, hj, z, hz, hu⟩ := hy
    let : IsOpenImmersion j := hj
    let : Smooth (j ≫ b) := SmoothOfRelativeDimension.smooth 1 (j ≫ b)
    rw [← hz]
    change z ∈ j ⁻¹ᵁ b.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    trivial
  have move (z : X) (e : f.fiberι s y = z) : z ∈ f.smoothLocus := by
    have hz : f z = s := by rw [← e]; exact hx
    clear hx
    clear x
    subst s
    have he : y = f.asFiber z := (f.fiberι (f z)).isEmbedding.injective
      (e.trans (f.fiberι_asFiber z).symm)
    rw [he] at hs
    exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus f z hs
  exact move _ rfl

/-- Smoothness of one lifted point in a residue fibre reflects to the corresponding
original point. The split-node alternative persists over arbitrary field extensions. -/
theorem actualMarkedSmoothLocus_of_fibreLift {Y : Scheme.{0}} {b : W ⟶ S}
    {j : Y ⟶ F.prestable.curve} {h : Y ⟶ W} (e : IsPullback j h F.prestable.projection b)
    (x : W) (y : h.fiber x) (hy : SmoothAt (h.fiberToSpecResidueField x) y) :
    letI := F.prestable.lfp
    j (h.fiberι x y) ∈ F.prestable.projection.smoothLocus := by
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  let f := F.prestable.projection
  let : Flat f := F.prestable.flat
  let : IsProper f := F.prestable.proper
  let : IsProper h := MorphismProperty.of_isPullback e (inferInstanceAs (IsProper f))
  let : LocallyOfFiniteType (h.fiberToSpecResidueField x) :=
    MorphismProperty.pullback_snd h (W.fromSpecResidueField x) inferInstance
  let H := isPullback_fiberToSpecResidueField_of_isPullback e x
  have hd := smoothAt_of_nodal_pullback (b.residueFieldMap x).hom H
    (F.prestable.geometricFibres _ (S.fromSpecResidueField (b x))).nodal y hy
  have hv := mem_locus_of_smoothAt_residue f (b x) _ hd
  change ((pullback.map h _ f _ j _ _ _ _ ≫ pullback.fst f _) y) ∈ f.smoothLocus at hv
  rw [pullback.map, pullback.lift_fst] at hv
  exact hv

namespace MarkedChartSpan

variable {q p} (D : StableMarkedCurveFamily T g (n + 1))
    (hD : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb D))
    (C : MarkedChartSpan q p (actualStableSelectedMarks Fin.castSuccEmb D hD) F W)

set_option maxHeartbeats 850000 in
-- Compare the given smooth mark on the original test with the same residue-field point.
/-- The additional marked section always maps to the smooth locus of the original
chart. No smoothness of the other points of the chart is required. -/
theorem extra_mem_smoothLocus (x : W) :
    letI := F.prestable.lfp
    C.toRight (extra D F hD C x) ∈ F.prestable.projection.smoothLocus := by
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  let s := W.fromSpecResidueField x
  let z := IsLocalRing.closedPoint (W.residueField x)
  let u := s ≫ C.left
  let i := Fin.last n
  let A := cartesianStableFamily D u
  let H := (IsPullback.of_hasPullback C.projection s).paste_horiz C.leftCart
  let v := H.isoPullback.inv
  let t := A.prestable.marks i
  let y := v (t z)
  have hy : SmoothAt (C.projection.fiberToSpecResidueField x) y :=
    smoothAt_transport H.isoPullback.symm _ H.isoPullback_inv_snd
      (actualStableMark_smoothAt_overField A i z)
  have he : (t ≫ v) ≫ pullback.fst C.projection s = s ≫ extra D F hD C := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc, Category.assoc t, H.isoPullback_inv_fst,
        Category.assoc s, extra_left, ← Category.assoc s]
      exact cartesianMarks_fst _ _ _ D.prestable.section_eq i
    · rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc t,
        H.isoPullback_inv_snd, Category.assoc s, extra_section, Category.comp_id]
      have ht : t ≫ pullback.snd D.prestable.projection u = 𝟙 _ := A.prestable.section_eq i
      exact (congrArg (fun f => f ≫ s) ht).trans (Category.id_comp _)
  have hp : C.projection.fiberι x y = extra D F hD C x := by
    change ((t ≫ v) ≫ pullback.fst C.projection s) z = _
    rw [he, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← hp]
  exact actualMarkedSmoothLocus_of_fibreLift F C.rightCart x y hy

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
