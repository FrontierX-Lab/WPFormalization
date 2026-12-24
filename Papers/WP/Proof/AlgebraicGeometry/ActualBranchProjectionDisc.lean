import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionBasic

/-! Whole affine preimages of basic opens of the parameter line, embedded in the target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {T : Scheme.{0}}
    {p : T ⟶ Spec (CommRingCat.of R)} {x : T}
    [IsLocalRing R]

structure Disc (p : T ⟶ Spec (CommRingCat.of R)) (x : T) (F : R[X] →ₐ[R] A) where
  s : R[X]
  unit : IsUnit (s.eval 0)
  inc : Spec (CommRingCat.of (Localization.Away (F s))) ⟶ T
  inc_open : IsOpenImmersion inc
  point : Spec (CommRingCat.of (Localization.Away (F s)))
  atPoint : inc point = x
  origin : algebraMap A (Localization.Away (F s)) (F X) ∈ point.asIdeal
  base : inc ≫ p = Spec.algebraMap R (Localization.Away (F s))

attribute [instance] Disc.inc_open

theorem Window.disc (W : Window p x A) (F : R[X] →ₐ[R] A) (hf : F.toRingHom.IsIntegral)
    (hx : p x = closedPoint R) (h₀ : F X ∈ W.centre.asIdeal)
    (hu : ∀ q, PrimeSpectrum.comap F.toRingHom q =
      PrimeSpectrum.comap F.toRingHom W.centre → q = W.centre) :
    ∃ (D : Disc p x F) (u : Spec (CommRingCat.of (Localization.Away (F D.s))) ⟶ W.src),
      u ≫ W.coord = Spec.algebraMap A (Localization.Away (F D.s)) ∧
        u ≫ W.inc = D.inc ∧ u D.point = W.point := by
  obtain ⟨s, hs, ht⟩ := whole_basic F.toRingHom hf W.centre hu W.coord.opensRange
    ⟨W.point, rfl⟩
  have he : PrimeSpectrum.comap (algebraMap R A) W.centre = closedPoint R :=
    W.centre_base.trans hx
  let L := Localization.Away (F s)
  let j := Spec.algebraMap A L
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (F s)
  have hr : Set.range j = (PrimeSpectrum.basicOpen (F s) : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range L (F s)
  have hl : Set.range j ⊆ Set.range W.coord := by rw [hr]; exact ht
  let u := IsOpenImmersion.lift W.coord j hl
  have hu' : u ≫ W.coord = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (u ≫ W.coord) := hu'.symm ▸ inferInstanceAs (IsOpenImmersion j)
  have : IsOpenImmersion u := IsOpenImmersion.of_comp u W.coord
  obtain ⟨z, hz⟩ : W.centre ∈ Set.range j := by rw [hr]; exact hs
  have hz' : u z = W.point := W.coord.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, hu']; exact hz)
  let D : Disc p x F := {
    s := s
    unit := origin_unit F W.centre he h₀ s hs
    inc := u ≫ W.inc
    inc_open := inferInstance
    point := z
    atPoint := by rw [Scheme.Hom.comp_apply, hz', W.atPoint]
    origin := by
      change F X ∈ (j z).asIdeal
      rw [hz]
      exact h₀
    base := by
      rw [Category.assoc, W.base, ← Category.assoc, hu']
      unfold j Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A L).symm) }
  exact ⟨D, u, hu', rfl, hz'⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
