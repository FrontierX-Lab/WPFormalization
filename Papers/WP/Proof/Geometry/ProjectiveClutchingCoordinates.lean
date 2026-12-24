import Papers.WP.Proof.Geometry.ProjectiveClutchingBundle

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal WP.CircleLift Set Topology Bundle

abbrev ClutchingModel := ℂ →L[ℂ] ℂ

def clutchingIndex (b : PLine) : Bool := Classical.choose (exists_lineChart b)

def clutchingTrivialization (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (i : Bool) :
    Trivialization ClutchingModel (TotalSpace.proj : ClutchingTotal f hf → PLine) :=
  (projectiveClutchingCore f hf).localTriv i

theorem clutchingTrivialization_baseSet (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (i : Bool) :
    (clutchingTrivialization f hf i).baseSet = (lineChart i).source := rfl

instance clutchingTrivialization_memAtlas (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (i : Bool) :
    MemTrivializationAtlas (clutchingTrivialization f hf i) := ⟨⟨i,rfl⟩⟩

theorem clutchingTrivialization_apply (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i : Bool) (b : PLine) (v : ClutchingFiber f hf b) :
    (clutchingTrivialization f hf i ⟨b,v⟩).2 =
      coordScalar (radialClutchingScalar f) (clutchingIndex b) i b • v := rfl

theorem clutchingTrivialization_symm (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) (v : ClutchingModel) :
    (clutchingTrivialization f hf i).symm b v =
      coordScalar (radialClutchingScalar f) i (clutchingIndex b) b • v := by
  exact (projectiveClutchingCore f hf).localTriv_symm_apply i hb v

def clutchingCoordinate (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) :
    ClutchingFiber f hf b ≃L[ℂ] ClutchingModel :=
  (clutchingTrivialization f hf i).continuousLinearEquivAt ℂ b hb

theorem clutchingCoordinate_apply (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) (v : ClutchingFiber f hf b) :
    clutchingCoordinate f hf i b hb v =
      coordScalar (radialClutchingScalar f) (clutchingIndex b) i b • v := rfl

theorem clutchingCoordinate_symm (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (i : Bool) (b : PLine) (hb : b∈(lineChart i).source) (v : ClutchingModel) :
    (clutchingCoordinate f hf i b hb).symm v =
      coordScalar (radialClutchingScalar f) i (clutchingIndex b) b • v :=
  clutchingTrivialization_symm f hf i b hb v

end WP.Geometry.ComplexClutching
