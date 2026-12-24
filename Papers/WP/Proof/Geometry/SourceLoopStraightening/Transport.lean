import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

noncomputable section
universe u v
namespace WP.V5.Stage1.SourceLoops
open Set WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration

variable {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]

/-- The literal loop functor along the given same-source isometry. -/
def mapLoop (E : X ≃ᵢ Y) (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    WP.External.ShortLoopStraighteningGeometry.ClosedLoop Y :=
  ClosedLoop.postcompose f ⟨E, E.continuous⟩

@[simp] theorem mapLoop_apply (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) (t : unitInterval) :
    (mapLoop E f).map t = E (f.map t) := rfl

@[simp] theorem mapLoop_reverse (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    mapLoop E f.reverse = (mapLoop E f).reverse := rfl

@[simp] theorem mapLoop_symm_mapLoop (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    mapLoop E.symm (mapLoop E f) = f := by
  apply ClosedLoop.ext_map
  ext t
  exact E.symm_apply_apply _

@[simp] theorem mapLoop_mapLoop_symm (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop Y) :
    mapLoop E (mapLoop E.symm f) = f := by
  apply ClosedLoop.ext_map
  ext t
  exact E.apply_symm_apply _

theorem mapLoop_simple_iff (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    (mapLoop E f).Simple ↔ f.Simple := by
  constructor
  · intro h s hs t ht he
    exact h hs ht (congrArg E he)
  · intro h s hs t ht he
    exact h hs ht (E.injective he)

theorem mapLoop_trace (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    (mapLoop E f).trace = E '' f.trace := by
  exact Set.range_comp E f.map

theorem mapLoop_length (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    (mapLoop E f).length = f.length := by
  simp only [ClosedLoop.length, eVariationOn, mapLoop_apply, E.isometry.edist_eq]

theorem mapLoop_freelyHomotopic (E : X ≃ᵢ Y)
    {f g : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X}
    (h : f.FreelyHomotopic g) :
    (mapLoop E f).FreelyHomotopic (mapLoop E g) :=
  ClosedLoop.homotopy_postcompose h ⟨E, E.continuous⟩

theorem mapLoop_unoriented (E : X ≃ᵢ Y)
    {f g : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X}
    (h : f.UnorientedFreelyHomotopic g) :
    (mapLoop E f).UnorientedFreelyHomotopic (mapLoop E g) := by
  rcases h with h | h
  · exact Or.inl (mapLoop_freelyHomotopic E h)
  · exact Or.inr (mapLoop_freelyHomotopic E h)

theorem mapLoop_unoriented_iff (E : X ≃ᵢ Y)
    (f g : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    (mapLoop E f).UnorientedFreelyHomotopic (mapLoop E g) ↔
      f.UnorientedFreelyHomotopic g := by
  constructor
  · intro h
    simpa only [mapLoop_symm_mapLoop] using mapLoop_unoriented E.symm h
  · exact mapLoop_unoriented E

theorem mapLoop_positiveHomotopyLength_iff (E : X ≃ᵢ Y)
    (f : WP.External.ShortLoopStraighteningGeometry.ClosedLoop X) :
    (mapLoop E f).PositiveHomotopyLength ↔ f.PositiveHomotopyLength := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun g hg => ?_⟩
    simpa only [mapLoop_length] using h (mapLoop E g) (mapLoop_unoriented E hg)
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun g hg => ?_⟩
    have hp : f.UnorientedFreelyHomotopic (mapLoop E.symm g) := by
      simpa only [mapLoop_symm_mapLoop] using mapLoop_unoriented E.symm hg
    simpa only [mapLoop_length] using h (mapLoop E.symm g) hp

end WP.V5.Stage1.SourceLoops
