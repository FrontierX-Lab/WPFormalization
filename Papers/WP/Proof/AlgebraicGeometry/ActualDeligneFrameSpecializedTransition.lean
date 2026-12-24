import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalFrameSpecialize

/-! Pulling a change of basis directly to a second test ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {S : Scheme.{0}} {g n : ℕ} {R T : Type} [CommRing R] [CommRing T]
    [IsLocalRing R] [Algebra ℂ R]
    {F : StableMarkedCurveFamily S g n}
    (p : Spec (CommRingCat.of R) ⟶ S)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hr : 2 < 2 * g + n)

theorem PowerFrame.specialized_transition {d r s : ℕ} (hd : 2 ≤ d) (x : PowerFrame F d r)
    (z : SectionBasis (cartesianStableFamily F p) d s) :
    Units.map (Spec.preimage t).hom.toMonoidHom ((x.basis p).unit z (Iso.refl _)) =
      (x.basis (t ≫ p)).unit (z.specialize t hr hd) (direct F p t) := by
  refine SectionBasis.unit_square _ _ _ t _ _ _ (direct F p t) (Iso.refl _)
    (x.basis_transport p t) ?_ ?_
  · intro j
    rw [forward_id, RingHom.id_apply, SectionBasis.specialize_val]
  · have he : changedIso (Iso.refl (cartesianStableFamily F p)) t =
        Iso.refl (cartesianStableFamily (cartesianStableFamily F p) t) := by
      apply Iso.ext
      exact (cartesianStableFamilyFunctor t).map_id _
    rw [he]

theorem TripleFrame.specialized_transition (x : TripleFrame F)
    (z : Triple (cartesianStableFamily F p)) :
    Units.map (Spec.preimage t).hom.toMonoidHom ((x.read p).transition z (Iso.refl _)) =
      (x.read (t ≫ p)).transition (z.specialize t hr) (direct F p t) := by
  simp only [Triple.transition, read, map_mul, map_pow, map_inv]
  rw [PowerFrame.specialized_transition p t hr (by decide : 2 ≤ 4),
    PowerFrame.specialized_transition p t hr (by decide : 2 ≤ 2),
    PowerFrame.specialized_transition p t hr (by decide : 2 ≤ 3)]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne
