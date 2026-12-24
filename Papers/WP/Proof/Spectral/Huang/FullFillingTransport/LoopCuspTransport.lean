import Papers.WP.Proof.External.ShortFullFillingGeometry
import Papers.WP.Proof.External.PantsFamilyUniqueness

/-! Actual topological loop/cusp transport. No filling-preservation premise
or selected cusp predicate is supplied. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.FullFillingTransportProof
open Set WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

def mapClosedLoop (h : X ≃ₜ Y) (f : ClosedLoop X) : ClosedLoop Y where
  map := ⟨fun t=>h (f.map t),h.continuous.comp f.map.continuous⟩
  closed := congrArg h f.closed

lemma mapClosedLoop_circleMap (h : X ≃ₜ Y) (f : ClosedLoop X) (z : LoopCircle) :
    (mapClosedLoop h f).circleMap z=h (f.circleMap z) := by
  induction z using Quot.inductionOn with
  | h t => rfl

lemma mapClosedLoop_trace (h : X ≃ₜ Y) (f : ClosedLoop X) :
    (mapClosedLoop h f).trace=h '' f.trace := Set.range_comp h f.map

/-- Genuine proper closed cusp-end geometry is transported, not merely a
numerical cusp tag or a cylinder with an omitted ordinary point. -/
def mapCuspEnd (h : X ≃ₜ Y) (f : ClosedLoop X) (E : CuspEndBoundedBy f) :
    CuspEndBoundedBy (mapClosedLoop h f) where
  map := ⟨fun p=>h (E.map p),h.continuous.comp E.map.continuous⟩
  closedEmbedding := h.isClosedEmbedding.comp E.closedEmbedding
  boundary := by
    intro z
    change h (E.map (z,⟨0,by simp⟩))=(mapClosedLoop h f).circleMap z
    rw [E.boundary,mapClosedLoop_circleMap]
  inner_open := by
    change IsOpen ((h ∘ E.map) '' {p:LoopCircle × Ici (0:ℝ) | 0<p.2.val})
    simpa only [Set.image_image,Function.comp_def] using h.isOpenMap _ E.inner_open
  frontier_eq := by
    change frontier (Set.range (h ∘ E.map))=(mapClosedLoop h f).trace
    rw [Set.range_comp,←h.image_frontier,E.frontier_eq,mapClosedLoop_trace]

end WP.V5.Spectral.FullFillingTransportProof
