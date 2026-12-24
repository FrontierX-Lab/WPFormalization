import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeGraph
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourPointExchange

/-! Rotation-preserving identifications of the actual successor maps,
with no condition on the directed root. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

variable {U V W : Type} {l n k : ℕ}

def origin (a : FiniteLabelledContour U l) : Option U :=
  some (a.contour.corner 0)

def Alignment (a : FiniteLabelledContour U l) (A : a.OppositeCornerPairing)
    (b : FiniteLabelledContour V n) (B : b.OppositeCornerPairing)
    (e : Dart l ≃ Dart n) (φ : Option U ≃ Option V) : Prop :=
  Function.Semiconj e (a.vertexRotation A) (b.vertexRotation B) ∧
    (∀ d, e (dartFlip d) = dartFlip (e d)) ∧
    (∀ d, φ (a.dartVertex d) = b.dartVertex (e d)) ∧
    ∀ x y, b.contour.successorGraph.dist (φ x) (φ y) = a.contour.successorGraph.dist x y

variable {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
  {b : FiniteLabelledContour V n} {B : b.OppositeCornerPairing}
  {c : FiniteLabelledContour W k} {C : c.OppositeCornerPairing}
  {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V}

theorem Alignment.symm (h : Alignment a A b B e φ) :
    Alignment b B a A e.symm φ.symm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    rw [Equiv.apply_symm_apply, h.1 _, Equiv.apply_symm_apply]
  · intro d
    apply e.injective
    rw [Equiv.apply_symm_apply, h.2.1 _, Equiv.apply_symm_apply]
  · intro d
    apply φ.injective
    rw [Equiv.apply_symm_apply, h.2.2.1, Equiv.apply_symm_apply]
  · intro x y
    rw [← h.2.2.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem Alignment.trans {f : Dart n ≃ Dart k} {ψ : Option V ≃ Option W}
    (h : Alignment a A b B e φ) (g : Alignment b B c C f ψ) :
    Alignment a A c C (e.trans f) (φ.trans ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    exact (congrArg f (h.1 d)).trans (g.1 _)
  · intro d
    exact (congrArg f (h.2.1 d)).trans (g.2.1 _)
  · intro d
    exact (congrArg ψ (h.2.2.1 d)).trans (g.2.2.1 _)
  · intro x y
    exact (g.2.2.2 _ _).trans (h.2.2.2 _ _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
