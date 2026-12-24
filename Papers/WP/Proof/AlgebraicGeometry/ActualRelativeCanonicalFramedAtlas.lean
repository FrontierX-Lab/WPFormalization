import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalCanonicalChartFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineLineFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAffineOverlap

/-! Choose the actual principal frame of a smooth or nodal chart at every
point of the original curve. Its affine overlaps are genuine scheme opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}

private abbrev unit (Y : Scheme.{0}) := SheafOfModules.unit Y.ringCatSheaf

/-- A principal frame of the actual original affine line about an original
point, with its literal distinguished element and inverse image point. -/
structure ActualRelativeCanonicalPointFrame (p : X ⟶ Spec (CommRingCat.of R)) (x : X) where
  chart : ActualRelativeCanonicalAffineChart p x
  element : chart.ring
  point : Spec chart.ring
  point_eq : chart.toOriginal point = x
  point_mem : point ∈ PrimeSpectrum.basicOpen element
  iso :
    let V : (Spec chart.ring).Opens := PrimeSpectrum.basicOpen element
    chart.line.restrict V.ι ≅ unit V.toScheme

namespace ActualRelativeCanonicalPointFrame

variable {p : X ⟶ Spec (CommRingCat.of R)} {x y : X}
  (F : ActualRelativeCanonicalPointFrame p x) (G : ActualRelativeCanonicalPointFrame p y)

/-- The chosen principal open lives on the actual affine chart. -/
abbrev principal : (Spec F.chart.ring).Opens := PrimeSpectrum.basicOpen F.element

/-- Its image is the exact frame domain on the original curve. -/
abbrev originalOpen : X.Opens := F.chart.frameOpen F.principal

/-- This original affine frame domain contains its prescribed point. -/
theorem originalOpen_mem : x ∈ F.originalOpen := by
  have h := F.chart.frameOpen_mem_of_chart_mem F.principal F.point_mem
  rw [F.point_eq] at h
  exact h

/-- The original domain of the principal frame is genuinely affine. -/
theorem originalOpen_isAffine : IsAffineOpen F.originalOpen := by
  let : IsAffine F.principal.toScheme := IsAffineOpen.Spec_basicOpen F.element
  exact F.chart.frameOpen_isAffine F.principal

/-- The literal local frame applies on every original smaller open. -/
abbrev lineOn {W : X.Opens} (h : W ≤ F.originalOpen) := F.chart.framedLineOn F.principal h

/-- The exact unit frame on each original smaller open. -/
abbrev lineOnIso {W : X.Opens} (h : W ≤ F.originalOpen) :=
  F.chart.framedLineOnIso F.principal h F.iso

/-- On an actual affine open inside the original frame domain, use the
map from its own spectrum back to the original affine chart. -/
def affineToChart {W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ F.originalOpen) :
    Spec Γ(X, W) ⟶ Spec F.chart.ring :=
  hW.isoSpec.inv ≫ X.homOfLE h ≫ F.chart.frameOpenToChart F.principal

instance affineToChart_isOpenImmersion {W : X.Opens} (hW : IsAffineOpen W)
    (h : W ≤ F.originalOpen) : IsOpenImmersion (F.affineToChart hW h) := by
  unfold affineToChart
  infer_instance

@[reassoc, simp] theorem affineToChart_comp {W : X.Opens} (hW : IsAffineOpen W)
    (h : W ≤ F.originalOpen) : F.affineToChart hW h ≫ F.chart.toOriginal = hW.fromSpec := by
  simp only [affineToChart, Category.assoc, F.chart.frameSubopenToChart_comp F.principal h]
  exact hW.isoSpec_inv_ι

/-- The literal intersection of any two original frame domains is affine
on the same original separated curve. -/
theorem intersection_isAffine [X.IsSeparated] : IsAffineOpen (F.originalOpen ⊓ G.originalOpen) :=
  F.originalOpen_isAffine.inf G.originalOpen_isAffine

/-- Choosing one such frame at each original point gives a genuine cover. -/
theorem originalOpen_cover (frame : ∀ z : X, ActualRelativeCanonicalPointFrame p z) :
    iSup (fun z => (frame z).originalOpen) = ⊤ := by
  apply top_unique
  intro z _
  exact Opens.mem_iSup.mpr ⟨z, (frame z).originalOpen_mem⟩

end ActualRelativeCanonicalPointFrame

/-- The original proper nodal family over an affine Noetherian base has an
actual principal frame of its canonical chart line at every original point. -/
theorem exists_actualRelativeCanonicalPointFrame
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) :
    Nonempty (ActualRelativeCanonicalPointFrame p x) := by
  obtain ⟨L⟩ := actualRelativeCanonicalAffineChart_cover p hNodal x
  obtain ⟨f, z, hz, hf, ⟨i⟩⟩ := L.exists_originalPrincipalOpenFrame
  exact ⟨⟨L, f, z, hz, hf, i⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
