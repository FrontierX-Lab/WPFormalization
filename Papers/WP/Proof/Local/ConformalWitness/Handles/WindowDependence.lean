import Papers.WP.Proof.Local.ConformalWitness.Handles.WindowOccurrence
import Mathlib.Topology.Homeomorph.Quotient

/-! Compact positive-genus occurrence in each true finite gluing depends
only on the actual FULL window, preserving all hyperbolic representatives. -/

noncomputable section

open Set Topology Relation
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Handles

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.Compact
open WP.V5.Local.ConformalWitness.CompactTopology

/-- A genuine topological embedding preserves an actual compact positive-
genus piece; the given original geometric pair is transported explicitly. -/
theorem compactPositivePiece_of_embedding {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    (hX : compactPositivePiece X) : compactPositivePiece Y := by
  obtain ⟨K, hK, B, p, b, hp, ⟨E⟩⟩ := hX
  let g : K → Y := fun x => f x.val
  have hg : IsEmbedding g := hf.comp IsEmbedding.subtypeVal
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ⟨range g, isCompact_range hg.continuous, hg.toHomeomorph '' B,
    p, b, hp, ⟨imagePairModel E hg⟩⟩

theorem compactPositivePiece_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (E : X ≃ₜ Y) :
    compactPositivePiece X ↔ compactPositivePiece Y :=
  ⟨compactPositivePiece_of_embedding E.isEmbedding,
    compactPositivePiece_of_embedding E.symm.isEmbedding⟩

/-- The same finite PSL atoms generate exactly the same restricted relation
on every original hyperbolic compact patch. -/
theorem windowStep_eq_of_fullWindow_eq {Gamma Delta : SurfaceGroup} {n : ℕ}
    (h : actualFullWindow Gamma (2 * n) = actualFullWindow Delta (2 * n)) (K : Set ℍ) :
    windowStep Gamma K n = windowStep Delta K n := by
  funext x y
  unfold windowStep
  rw [h]

/-- A true point-preserving homeomorphism of the two finite gluing models.
It does not posit any global homeomorphism of the original complete surfaces. -/
def windowModelHomeomorph {Gamma Delta : SurfaceGroup} {n : ℕ}
    (h : actualFullWindow Gamma (2 * n) = actualFullWindow Delta (2 * n)) (K : Set ℍ) :
    WindowGluing Gamma K n ≃ₜ WindowGluing Delta K n :=
  Homeomorph.Quotient.congrRight fun x y => by
    change EqvGen (windowStep Gamma K n) x y ↔ EqvGen (windowStep Delta K n) x y
    rw [windowStep_eq_of_fullWindow_eq h K]

theorem windowModelHomeomorph_point {Gamma Delta : SurfaceGroup} {n : ℕ}
    (h : actualFullWindow Gamma (2 * n) = actualFullWindow Delta (2 * n))
    (K : Set ℍ) (x : K) :
    windowModelHomeomorph h K (Quotient.mk _ x) = Quotient.mk _ x := rfl

theorem windowModelHomeomorph_inverse_point {Gamma Delta : SurfaceGroup} {n : ℕ}
    (h : actualFullWindow Gamma (2 * n) = actualFullWindow Delta (2 * n))
    (K : Set ℍ) (x : K) :
    (windowModelHomeomorph h K).symm (Quotient.mk _ x) = Quotient.mk _ x := rfl

/-- Each finite piece occurrence is genuinely a single-FULL-window
observable. Its Borel measurability is not asserted by fiber invariance. -/
theorem windowPositivePiece_iff_of_fullWindow_eq {Gamma Delta : SurfaceGroup} {n : ℕ}
    (h : actualFullWindow Gamma (2 * n) = actualFullWindow Delta (2 * n)) :
    windowPositivePiece Gamma n ↔ windowPositivePiece Delta n :=
  compactPositivePiece_homeomorph (windowModelHomeomorph h _)

end WP.V5.Local.ConformalWitness.Handles
