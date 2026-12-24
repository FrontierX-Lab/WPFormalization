import Papers.WP.Proof.Geometry.ClutchingHyperplaneCoordinates

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal ProjectiveLineBundle AnalyticBundleGluing Set Topology Bundle
open scoped Manifold ContDiff

abbrev hyperplaneClutchingCover (i : Bool) : Set PLine := (lineChart i).source

theorem hyperplaneClutching_target_subset (i : Bool) :
    hyperplaneClutchingCover i ⊆ (hyperplaneTrivialization i).baseSet := by
  rw [hyperplaneTrivialization_baseSet]

def clutchingHyperplaneLocalEquiv (i : Bool) (b : PLine) (hb : b∈hyperplaneClutchingCover i) :
    IdentityClutchingFiber b ≃L[ℂ] HyperplaneFiber b :=
  scaledFiberEquiv (clutchingTrivialization identityBoundary identityBoundary_ne_zero i)
    (hyperplaneTrivialization i) (hyperplaneClutchingCover i) (fun _ h => h)
    (hyperplaneClutching_target_subset i) (fun _ => 1) (fun _ _ => one_ne_zero) b hb

theorem clutchingHyperplaneLocalEquiv_coordinate (i : Bool) (b : PLine)
    (hb : b∈hyperplaneClutchingCover i) (v : IdentityClutchingFiber b) :
    hyperplaneModelCoordinate i b hb (clutchingHyperplaneLocalEquiv i b hb v)=
      clutchingCoordinate identityBoundary identityBoundary_ne_zero i b hb v := by
  have h := scaledMap_coordinates (𝕜:=ℂ)
    (clutchingTrivialization identityBoundary identityBoundary_ne_zero i)
    (hyperplaneTrivialization i) (hyperplaneClutchingCover i) (fun _ h => h)
    (hyperplaneClutching_target_subset i) (fun _ => 1) (fun _ _ => one_ne_zero)
    (⟨b,v⟩ : IdentityClutchingTotal) hb
  simp only [scaledMap,dite_eq_left hb,one_smul] at h
  convert h using 1 <;> rfl

theorem clutchingHyperplaneLocalEquiv_compatible (i j : Bool) (b : PLine)
    (hi : b∈hyperplaneClutchingCover i) (hj : b∈hyperplaneClutchingCover j) :
    clutchingHyperplaneLocalEquiv i b hi=clutchingHyperplaneLocalEquiv j b hj := by
  apply ContinuousLinearEquiv.ext
  funext v
  apply (hyperplaneModelCoordinate j b hj).injective
  calc
    hyperplaneModelCoordinate j b hj (clutchingHyperplaneLocalEquiv i b hi v) =
        coordScalar (radialClutchingScalar identityBoundary) i j b •
          hyperplaneModelCoordinate i b hi (clutchingHyperplaneLocalEquiv i b hi v) :=
      hyperplaneModelCoordinate_change i j b hi hj _
    _ = coordScalar (radialClutchingScalar identityBoundary) i j b •
          clutchingCoordinate identityBoundary identityBoundary_ne_zero i b hi v := by
      rw [clutchingHyperplaneLocalEquiv_coordinate]
    _ = clutchingCoordinate identityBoundary identityBoundary_ne_zero j b hj v :=
      (clutchingCoordinate_change identityBoundary identityBoundary_ne_zero i j b hi hj v).symm
    _ = hyperplaneModelCoordinate j b hj (clutchingHyperplaneLocalEquiv j b hj v) :=
      (clutchingHyperplaneLocalEquiv_coordinate j b hj v).symm

def clutchingHyperplaneFiberEquiv (b : PLine) : IdentityClutchingFiber b ≃L[ℂ] HyperplaneFiber b :=
  scalarAtlasFiberEquiv hyperplaneClutchingCover exists_lineChart
    (clutchingTrivialization identityBoundary identityBoundary_ne_zero) hyperplaneTrivialization
    (fun _ _ h => h) hyperplaneClutching_target_subset (fun _ _ => 1) (fun _ _ _ => one_ne_zero) b

/-- The source core topology and target original Hom-bundle topology are unchanged. -/
def clutchingHyperplaneHomeomorph : IdentityClutchingTotal ≃ₜ HyperplaneTotal :=
  scalarAtlasHomeomorph (n:=0) 𝓘(ℂ) hyperplaneClutchingCover exists_lineChart
    (fun i => (lineChart i).open_source)
    (clutchingTrivialization identityBoundary identityBoundary_ne_zero) hyperplaneTrivialization
    (fun _ _ h => h) hyperplaneClutching_target_subset (fun _ _ => 1) (fun _ _ _ => one_ne_zero)
    (fun _ => contMDiffOn_const) clutchingHyperplaneLocalEquiv_compatible

theorem clutchingHyperplaneHomeomorph_fiber (b : PLine) (v : IdentityClutchingFiber b) :
    clutchingHyperplaneHomeomorph ⟨b,v⟩=⟨b,clutchingHyperplaneFiberEquiv b v⟩ := rfl

theorem clutchingHyperplaneHomeomorph_symm_fiber (b : PLine) (v : HyperplaneFiber b) :
    clutchingHyperplaneHomeomorph.symm ⟨b,v⟩=⟨b,(clutchingHyperplaneFiberEquiv b).symm v⟩ := rfl

theorem clutchingHyperplaneHomeomorph_proj (p : IdentityClutchingTotal) :
    (clutchingHyperplaneHomeomorph p).proj=p.proj := rfl

theorem clutchingHyperplaneHomeomorph_symm_proj (p : HyperplaneTotal) :
    (clutchingHyperplaneHomeomorph.symm p).proj=p.proj := rfl

theorem clutchingHyperplaneHomeomorph_coordinates (i : Bool) (p : IdentityClutchingTotal)
    (hp : p.proj∈(lineChart i).source) :
    (hyperplaneTrivialization i (clutchingHyperplaneHomeomorph p)).2=
      (clutchingTrivialization identityBoundary identityBoundary_ne_zero i p).2 := by
  exact (scalarAtlasEquiv_coordinates hyperplaneClutchingCover exists_lineChart
    (clutchingTrivialization identityBoundary identityBoundary_ne_zero) hyperplaneTrivialization
    (fun _ _ h => h) hyperplaneClutching_target_subset (fun _ _ => 1) (fun _ _ _ => one_ne_zero)
    clutchingHyperplaneLocalEquiv_compatible i p hp).trans (one_smul ℂ _)

theorem clutchingHyperplaneHomeomorph_symm_coordinates (i : Bool) (p : HyperplaneTotal)
    (hp : p.proj∈(lineChart i).source) :
    (clutchingTrivialization identityBoundary identityBoundary_ne_zero i
      (clutchingHyperplaneHomeomorph.symm p)).2=(hyperplaneTrivialization i p).2 := by
  have h := clutchingHyperplaneHomeomorph_coordinates i (clutchingHyperplaneHomeomorph.symm p)
    (by rwa [clutchingHyperplaneHomeomorph_symm_proj])
  rw [clutchingHyperplaneHomeomorph.apply_symm_apply] at h
  exact h.symm

theorem clutchingHyperplaneFiberEquiv_coordinates (i : Bool) (b : PLine)
    (hb : b∈(lineChart i).source) (v : IdentityClutchingFiber b) :
    hyperplaneFiberEquiv i b hb (clutchingHyperplaneFiberEquiv b v)=
      clutchingCoordinate identityBoundary identityBoundary_ne_zero i b hb v 1 := by
  have h := congrArg (fun L : ClutchingModel => L 1)
    (clutchingHyperplaneHomeomorph_coordinates i ⟨b,v⟩ hb)
  change hyperplaneModelCoordinate i b hb (clutchingHyperplaneFiberEquiv b v) 1=_ at h
  rwa [hyperplaneModelCoordinate_one] at h

end WP.Geometry.ComplexClutching
