import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleFieldPointOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Every actual point fibre of an étale scheme map is discrete. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual point fibre of an original étale comparison is discrete,
as each of its actual residue-field neighbourhoods is open. -/
theorem actualEtale_fibre_isDiscrete {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] (x : Y) :
    _root_.IsDiscrete (f ⁻¹' ({x} : Set Y)) := by
  let p := f.fiberToSpecResidueField x
  let : Etale p := by
    change Etale (pullback.snd f (Y.fromSpecResidueField x))
    infer_instance
  have hClosed : DiscreteTopology (f.fiber x) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro z
    obtain ⟨L, _, i, hOpen, y, hy, _⟩ := actualEtaleFieldScheme_fieldOpenAt p z
    let : IsOpenImmersion i := hOpen
    have hRange : Set.range i = {z} := Set.range_eq_singleton fun w => (congrArg i (Subsingleton.elim w y)).trans hy
    rw [← hRange, ← Set.image_univ]
    exact i.isOpenEmbedding.isOpenMap _ isOpen_univ
  simpa [Scheme.Hom.range_fiberι] using
    (isDiscrete_univ_iff.mpr hClosed).image (f.fiberι x).isEmbedding.toIsInducing

end WP.AlgebraicGeometry.MarkedCurves
