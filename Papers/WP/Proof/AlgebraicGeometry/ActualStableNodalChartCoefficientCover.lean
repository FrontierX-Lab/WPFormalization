import Papers.WP.Proof.AlgebraicGeometry.ActualStableNodalChartCoefficientModel

/-! The original curve admits a finite étale cover retaining the actual
nodal charts and their finite coefficient models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R] [DecidableEq R]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- The actual étale map from a chosen smooth or nodal neighbourhood,
with a finite coefficient model of the affine tower in the nodal case. -/
structure ActualStableNodalCoefficientCoverChart (x : F.prestable.curve) where
  source : Scheme.{0}
  intoOriginal : source ⟶ F.prestable.curve
  point : source
  point_eq : intoOriginal point = x
  etale : Etale intoOriginal
  chart :
    (IsOpenImmersion intoOriginal ∧ SmoothOfRelativeDimension 1
      (intoOriginal ≫ F.prestable.projection)) ∨
    (∃ (c : ActualRelativeStandardNodeChart F.prestable.projection intoOriginal)
      (N : ActualFiniteCoefficientNodalAffineNeighbourhood K R c point),
      IsIso N.toNeighbourhood)

private theorem exists_actualStableNodalCoefficientCoverChart (x : F.prestable.curve) :
    Nonempty (ActualStableNodalCoefficientCoverChart K R F x) := by
  rcases actualStableMarkedCurvePoint_finiteCoefficientNodalChart K R F x with hSmooth | hNodal
  · obtain ⟨Z, j, z, hz, hOpen, hDim⟩ := hSmooth
    let _ : IsOpenImmersion j := hOpen
    exact ⟨⟨Z, j, z, hz, inferInstance, Or.inl ⟨hOpen, hDim⟩⟩⟩
  · obtain ⟨Z, j, z, hz, hEt, c, ⟨N⟩⟩ := hNodal
    let _ : Etale j := hEt
    let _ : CommRing c.coeff := c.coeffRing
    let _ : IsOpenImmersion N.toNeighbourhood := N.open_toNeighbourhood
    let _ : Etale c.n := c.nEtale
    let j' := N.toNeighbourhood ≫ j
    let c' : ActualRelativeStandardNodeChart F.prestable.projection j' := {
      coeff := c.coeff
      coeffRing := c.coeffRing
      smoothing := c.smoothing
      v := c.v
      vEtale := c.vEtale
      n := N.toNeighbourhood ≫ c.n
      projection_eq := N.projection_eq }
    let N' : ActualFiniteCoefficientNodalAffineNeighbourhood K R c' N.point := {
      ring := N.ring
      toNeighbourhood := 𝟙 _
      open_toNeighbourhood := inferInstance
      point := N.point
      point_eq := rfl
      projection_eq := by simp only [Category.id_comp, c'.projection_eq]
      coefficientModel := by simpa only [c', Category.id_comp] using N.coefficientModel }
    have hIso : IsIso N'.toNeighbourhood := inferInstanceAs (IsIso (𝟙 (Spec N.ring)))
    have hPoint : j' N.point = x := by rw [Scheme.Hom.comp_apply, N.point_eq, hz]
    exact ⟨⟨Spec N.ring, j', N.point, hPoint, inferInstance, Or.inr ⟨c', N', hIso⟩⟩⟩

/-- Properness gives a finite jointly surjective family of the genuine
original étale charts. Each nodal chart retains the affine coefficient
model of its literal relative node equation. -/
theorem exists_actualStableNodalCoefficientCover :
    ∃ (s : Finset ↥F.prestable.curve)
      (c : ∀ x : s, ActualStableNodalCoefficientCoverChart K R F x.1),
      ∀ z : F.prestable.curve, ∃ x : s, z ∈ Set.range (c x).intoOriginal := by
  classical
  let p := F.prestable.projection
  let _ : IsProper p := F.prestable.proper
  let _ : CompactSpace ↥F.prestable.curve := QuasiCompact.compactSpace_of_compactSpace p
  let c (x : F.prestable.curve) := (exists_actualStableNodalCoefficientCoverChart K R F x).some
  let U (x : F.prestable.curve) := Set.range (c x).intoOriginal
  have hOpen (x : F.prestable.curve) : IsOpen (U x) := by
    let _ : Etale (c x).intoOriginal := (c x).etale
    exact (c x).intoOriginal.isOpenMap.isOpen_range
  have hCover : (Set.univ : Set F.prestable.curve) ⊆ ⋃ x, U x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (c x).point, (c x).point_eq⟩
  have hCompact : IsCompact (Set.univ : Set F.prestable.curve) := isCompact_univ
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover U hOpen hCover
  refine ⟨s, fun x ↦ c x.1, fun z ↦ ?_⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨⟨x, hx⟩, hz⟩

end WP.AlgebraicGeometry.MarkedCurves
