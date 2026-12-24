import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyNormalize

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Deligne.Split

theorem stable_smooth (C : StableMarkedCurveFamily k₀ g n)
    (h : ∀ x, SmoothAt C.prestable.projection x) : Smooth C.prestable.projection := by
  let _ := C.prestable.lfp
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨P,j,hj,z,rfl,hs⟩ := h x
  let _ : Smooth (j ≫ C.prestable.projection) := SmoothOfRelativeDimension.smooth 1 _
  change z ∈ j ⁻¹ᵁ C.prestable.projection.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem enumerate [IsNoetherian X] (x : X) :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ IrreducibleComponent X) := by
  let I := ↥(irreducibleComponents ↥X)
  let _ : Finite I := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let _ : Nonempty I := ⟨⟨_,irreducibleComponent_mem_irreducibleComponents x⟩⟩
  have h : 0 < Nat.card I := Nat.card_pos
  exact ⟨Nat.card I - 1,⟨(finCongr (Nat.sub_add_cancel h)).trans (Finite.equivFin I).symm⟩⟩

local notation "o" => IsLocalRing.closedPoint ℂ

theorem central_plane (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily k₀ g n)
    (a : ℂ → Point C.prestable.curve) (ha : ∀ z, Plot a z)
    (hb : ∀ z, a z ≫ C.prestable.projection = 𝟙 _)
    (ho : ∀ z, SmoothAt C.prestable.projection (a z (o)))
    (he : ∀ z i, a z ≠ C.prestable.marks i) (z : ℂ) : a z = a 0 := by
  by_cases h : ∀ x, SmoothAt C.prestable.projection x
  · let _ := stable_smooth C h
    exact StableReal.Joint.Surface.punctured_plane hr C a ha hb he z
  let _ := C.prestable.proper
  let _ := stable_noetherian C
  let _ := stable_reduced C
  let _ := finite_aut C
  let p := C.prestable.projection
  let P := stable_fibre C
  let _ : Nonempty ↥C.prestable.curve := ⟨a 0 (o)⟩
  let _ := actualFieldScheme_connected_of_groundConstants_surjective p P.constants.surjective
  obtain ⟨m,⟨e⟩⟩ := enumerate (a 0 (o))
  obtain ⟨j,b,hb',hv⟩ := normalized_lift p e ha ho
  have hh := component_plane p e C.prestable.marks j P.nodal P.dimension.le
    C.prestable.section_eq hr P.genus (not_forall.mp h) b hb'
    (fun w => by rw [hv]; exact hb w) (fun w => by rw [hv]; exact ho w)
    (fun w i => by rw [hv]; exact he w i) z
  rw [← hv z,hh,hv]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
