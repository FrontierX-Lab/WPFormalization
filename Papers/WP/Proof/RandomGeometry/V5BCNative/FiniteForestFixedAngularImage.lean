import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestAssemblyBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRerootCoordinates

/-! Exact unweighted density on each genuine angular chart: pushing the
original product restrictions through assembly and physical leaf rerooting
gives the original angle volume restricted to the actual chart image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Set Common Common.Followup VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def forestFixedAngleDomain (p : PatchShape) (a : BlackPort p → Shape) :
    Set (Coordinates p.shape × (∀ j, Coordinates (a j))) :=
  {x | BlobPatchCell p x} ×ˢ Set.univ.pi (fun j => {y | StrictAdmissible (Real.pi / 2) (a j) y})

theorem measurableSet_forestFixedAngleDomain (p : PatchShape) (a : BlackPort p → Shape) :
    MeasurableSet (forestFixedAngleDomain p a) :=
  (measurableSet_blobPatchCell p).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_strictAdmissible _ _)

def forestFixedAngularReroot (p : PatchShape) (a : BlackPort p → Shape) (k : ℕ) :
    (Coordinates p.shape × (∀ j, Coordinates (a j))) ≃ᵐ
      Coordinates (afterLeafSuccessors (forestFixedShape p a) k) :=
  (forestFixedAngularChart p a).trans (afterLeafSuccessorsCoordinates (forestFixedShape p a) k)

theorem forestFixedAngularReroot_measurePreserving (p : PatchShape) (a : BlackPort p → Shape)
    (k : ℕ) :
    MeasurePreserving (forestFixedAngularReroot p a k)
      ((WP.V5.BC.angleVolume p.shape).prod (Measure.pi fun j => WP.V5.BC.angleVolume (a j)))
      (WP.V5.BC.angleVolume (afterLeafSuccessors (forestFixedShape p a) k)) :=
  (afterLeafSuccessorsCoordinates_measurePreserving _ _).comp
    (forestFixedAngularChart_measurePreserving p a)

theorem forestFixedDomainAngularMeasure (p : PatchShape) (a : BlackPort p → Shape) :
    (patchCellMeasure p).prod (Measure.pi fun j => cellMeasure (Real.pi / 2) (a j)) =
      ((WP.V5.BC.angleVolume p.shape).prod (Measure.pi fun j => WP.V5.BC.angleVolume (a j))).restrict
        (forestFixedAngleDomain p a) := by
  let ν (j : BlackPort p) := WP.V5.BC.angleVolume (a j)
  let T (j : BlackPort p) := {y : Coordinates (a j) | StrictAdmissible (Real.pi / 2) (a j) y}
  letI (j : BlackPort p) : SigmaFinite (ν j) := by
    change SigmaFinite (Measure.pi (fun _ : Fin (a j).numNodes => (volume : Measure (ℝ × ℝ))))
    infer_instance
  have hPi := Measure.restrict_pi_pi ν T
  unfold forestFixedAngleDomain patchCellMeasure
  simp_rw [Common.Followup.cellMeasure_eq_strict]
  change ((WP.V5.BC.angleVolume p.shape).restrict _).prod
    (Measure.pi fun j => (ν j).restrict (T j)) =
      ((WP.V5.BC.angleVolume p.shape).prod (Measure.pi ν)).restrict _
  rw [← hPi,Measure.prod_restrict]

/-- The exact chart contribution of the original angular cells is the
unweighted restricted measure of its literal image, for any chosen root. -/
theorem forestFixedAngularReroot_map_originalCells (p : PatchShape) (a : BlackPort p → Shape)
    (k : ℕ) :
    ((patchCellMeasure p).prod (Measure.pi fun j => cellMeasure (Real.pi / 2) (a j))).map
        (forestFixedAngularReroot p a k) =
      (WP.V5.BC.angleVolume (afterLeafSuccessors (forestFixedShape p a) k)).restrict
        ((forestFixedAngularReroot p a k) '' forestFixedAngleDomain p a) := by
  let E := forestFixedAngularReroot p a k
  let S := forestFixedAngleDomain p a
  let μ := (WP.V5.BC.angleVolume p.shape).prod (Measure.pi fun j => WP.V5.BC.angleVolume (a j))
  rw [forestFixedDomainAngularMeasure]
  have hPre : E ⁻¹' (E '' S) = S := Set.preimage_image_eq _ E.injective
  change (μ.restrict S).map E = _
  calc
    _ = (μ.restrict (E ⁻¹' (E '' S))).map E := by rw [hPre]
    _ = (μ.map E).restrict (E '' S) := (E.restrict_map μ _).symm
    _ = _ := by rw [(forestFixedAngularReroot_measurePreserving p a k).map_eq]

end WP.V5.Brownian.BC.FiniteForestCoding
