import Papers.WP.Proof.Critical.PantsClusterLoopTopology
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.External.ShortLoopStraighteningGeometry

/-- OWN exact reparametrization of two continuous embedded actual circle
maps with the same whole image. Compactness supplies the circle inverse;
no inverse continuity of the annulus/target map is assumed. -/
theorem same_range_circle_reparam {X : Type} [TopologicalSpace X] [T2Space X]
    (f g : C(LoopCircle, X)) (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : range f = range g) :
    ∃ e : LoopCircle ≃ₜ LoopCircle, ∀ z, g (e z) = f z := by
  let F := f.continuous.isClosedEmbedding hf |>.isEmbedding.toHomeomorph
  let G := g.continuous.isClosedEmbedding hg |>.isEmbedding.toHomeomorph
  let e := (F.trans (Homeomorph.setCongr hr)).trans G.symm
  refine ⟨e, ?_⟩
  intro z
  have h : G (e z) = (Homeomorph.setCongr hr) (F z) :=
    G.apply_symm_apply ((Homeomorph.setCongr hr) (F z))
  exact congrArg Subtype.val h

end WP.V5.Stage1.CollarInjectivity
