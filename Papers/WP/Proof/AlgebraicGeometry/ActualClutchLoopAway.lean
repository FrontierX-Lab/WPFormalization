import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopOrigin

/-! The two-point pinching is unchanged on the entire complement of the chosen points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
variable (f l : B →ₐ[K] K)

local notation "D" => (f.equalizer l)
local notation "p" => Spec.algebraMap D B
local notation "z" => actualPinchOriginResidue f l

theorem away_iso : IsIso (p ∣_ away f l) := by
  let V := away f l
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms Scheme)
  intro x
  obtain ⟨a,ha,hx⟩ := separator (z) (x := x.val) x.property
  let A := PrimeSpectrum.basicOpen a
  have hs : A ≤ V := by
    intro y hy
    change y ≠ point (z) o
    intro he
    subst y
    have hw : a ∈ (point (z) o).asIdeal := by
      rw [point_ker,RingHom.mem_ker]
      exact ha
    exact hy hw
  refine ⟨V.ι ⁻¹ᵁ A,hx,?_⟩
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (morphismRestrictRestrict p V (V.ι ⁻¹ᵁ A))).mpr
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr hs]
  exact principal f l a ha

theorem away_open : IsOpenImmersion ((p ⁻¹ᵁ away f l).ι ≫ p) := by
  let _ := away_iso f l
  rw [← morphismRestrict_ι]
  infer_instance

theorem away_range : Set.range ((p ⁻¹ᵁ away f l).ι ≫ p) = (away f l : Set (pt D)) := by
  let _ := away_iso f l
  rw [← morphismRestrict_ι]
  change Set.range (fun x => (away f l).ι ((p ∣_ away f l) x)) = _
  rw [show (fun x => (away f l).ι ((p ∣_ away f l) x)) =
    (away f l).ι ∘ (p ∣_ away f l) from rfl, Set.range_comp, (p ∣_ away f l).surjective.range_eq,
    Set.image_univ,Scheme.Opens.range_ι]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
