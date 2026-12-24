import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowWinding

/-! Exchanging the root and marked vertex reverses the signed seam
crossing count for every closed path away from both endpoints. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {U V : Type} {l n m : ℕ} {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {c : FiniteLabelledContour V n} {C : c.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} {f y : Dart n → ℝ}

theorem Potential.pull (h : Alignment a A c C e φ) (hy : Potential c C f y) :
    Potential a A (f ∘ e) (y ∘ e) := by
  constructor
  · intro d
    simp only [Function.comp_apply, h.1 d, h.2.1 d, hy.1]
  · intro d
    simp only [Function.comp_apply, h.2.1 d, hy.2]

theorem interior.pull (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c) (hi : interior c f) :
    interior a (f ∘ e) := by
  intro d hd
  apply hi
  rw [← h.2.2.1]
  rcases hd with he | he
  · exact Or.inr ((congrArg φ he).trans h₀)
  · exact Or.inl ((congrArg φ he).trans h₁)

theorem winding_reverse (h : Alignment a A c C e φ)
    (h₀ : φ (origin a) = none) (h₁ : φ none = origin c)
    (hl : l = 2 * m) (hu : Nat.card U = m + 1)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hc : closed c f) (hi : interior c f) :
    winding a (f ∘ e) = -winding c f := by
  obtain ⟨y, hy⟩ := potential_exists c C hn hv hc
  let d := firstDart a
  let b := e.symm (firstDart c)
  have hd : a.dartVertex d = origin a := firstDart_vertex _
  have hb : a.dartVertex b = none := by
    apply φ.injective
    unfold b
    rw [h₁, h.2.2.1, Equiv.apply_symm_apply, firstDart_vertex]
  have he₁ : c.dartVertex (e d) = none := by rw [← h.2.2.1, hd, h₀]
  have he₂ : c.dartVertex (e b) = origin c := by rw [← h.2.2.1, hb, h₁]
  have hq := (Potential.pull h hy).winding hl hu (interior.pull h h₀ h₁ hi) d b hd hb
  rw [hq, hy.winding hn hv hi (e b) (e d) he₂ he₁, neg_sub]
  rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
