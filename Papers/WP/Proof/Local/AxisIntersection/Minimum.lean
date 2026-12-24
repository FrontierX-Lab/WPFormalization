import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.SigmaCompact

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AxisIntersection
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier

/-- The literal minimum-displacement locus can be tested against ALL points.
This does not assume that the displacement infimum is attained. -/
theorem mem_axisSet_iff_all_displacements (g : PSL2) (z : ℍ) :
    z ∈ axisSet g ↔ ∀ w : ℍ, dist z (g • z) ≤ dist w (g • w) := by
  have hb : BddBelow (range fun w : ℍ => dist w (g • w)) :=
    ⟨0,by rintro _ ⟨w,rfl⟩; exact dist_nonneg⟩
  have hn : (range fun w : ℍ => dist w (g • w)).Nonempty := range_nonempty _
  constructor
  · intro hz w
    change dist z (g • z) = _ at hz
    rw [hz]
    exact csInf_le hb (mem_range_self w)
  · intro hz
    change dist z (g • z) = _
    exact le_antisymm (le_csInf hn (by rintro _ ⟨w,rfl⟩; exact hz w))
      (csInf_le hb (mem_range_self z))

/-- The universal graph of the ACTUAL PSL minimum-displacement locus is
closed. In particular no axis choice or translation-length regularity field
is required, even on elliptic, parabolic or identity inputs. -/
theorem isClosed_axisSet_graph : IsClosed {p : PSL2 × ℍ | p.2 ∈ axisSet p.1} := by
  have he : {p : PSL2 × ℍ | p.2 ∈ axisSet p.1} =
      ⋂ w : ℍ, {p : PSL2 × ℍ | dist p.2 (p.1 • p.2) ≤ dist w (p.1 • w)} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_axisSet_iff_all_displacements]
  rw [he]
  exact isClosed_iInter fun w => isClosed_le
    (continuous_snd.dist (continuous_fst.smul continuous_snd))
    (continuous_const.dist (continuous_fst.smul continuous_const))

end WP.V5.Local.AxisIntersection
