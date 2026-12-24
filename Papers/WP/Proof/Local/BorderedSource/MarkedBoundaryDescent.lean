import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryTransport

/-! A choice of representatives on each labelled WP slice realizes every
marking of that slice, including the zero-boundary case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedWP

universe u v w

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)

/-- Construct one surface for each unmarked point and recover coordinates
for all its labelled representatives. -/
theorem exists_native_family_of_marked_boundaries
    (hreal : ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)) (x : Fin k → ℝ),
      (∀ i, 0 < x i) →
      ∀ ρ : BorderedWP.MarkedRepresentation (W.typeData h (a + k) hs).referencePeripheral
        (carrierBoundaryLengths a x),
      ∃ N : HuangBorderedSurface.{u, w} h a k x, RealizesMarkedBoundaries N ρ) :
    ∃ M : HuangBorderedModuliFamily.{u, v, w} G, Nonempty (NativeBorderedFamilySource D M) := by
  classical
  have hp (h a k : ℕ) (hs : WP.Stable h (a + k)) (x : Fin k → ℝ)
      (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x)) :
      ∃ N : HuangBorderedSurface.{u, w} h a k x,
        ∀ ρ : BorderedWP.MarkedRepresentation (W.typeData h (a + k) hs).referencePeripheral
          (carrierBoundaryLengths a x),
        nativeSourcePoint D h a k hs x hx ρ = X → RealizesMarkedBoundaries N ρ := by
    let e := (D.typeSource h (a + k) hs).toOriginal (carrierBoundaryLengths a x)
      (carrier_lengths_nonnegative a x hx)
    obtain ⟨ρ, hρ⟩ : ∃ ρ, BorderedWP.toModuli ρ = e.symm X :=
      Quot.exists_rep (e.symm X)
    obtain ⟨N, hN⟩ := hreal h a k hs x hx ρ
    refine ⟨N, ?_⟩
    intro σ hσ
    have he : BorderedWP.toModuli ρ = BorderedWP.toModuli σ := by
      rw [hρ]
      exact e.symm_apply_eq.mpr hσ.symm
    obtain ⟨_, C, _⟩ := hreal h a k hs x hx σ
    exact hN.change he C.geometry
  let M : HuangBorderedModuliFamily.{u, v, w} G :=
    ⟨fun h a k hs x hx X => (hp h a k hs x hx X).choose⟩
  have hM (h a k : ℕ) (hs : WP.Stable h (a + k)) (x : Fin k → ℝ)
      (hx : ∀ i, 0 < x i)
      (ρ : BorderedWP.MarkedRepresentation (W.typeData h (a + k) hs).referencePeripheral
        (carrierBoundaryLengths a x)) :
      RealizesMarkedBoundaries (nativeAt D M h a k hs x hx ρ) ρ :=
    (hp h a k hs x hx (nativeSourcePoint D h a k hs x hx ρ)).choose_spec ρ rfl
  exact ⟨M, ⟨{
    core := fun h a k hs x hx ρ => (hM h a k hs x hx ρ).choose
    boundary_labels := fun h a k hs x hx ρ => (hM h a k hs x hx ρ).choose_spec
  }⟩⟩

end WP.V5.Local.BorderedSource
