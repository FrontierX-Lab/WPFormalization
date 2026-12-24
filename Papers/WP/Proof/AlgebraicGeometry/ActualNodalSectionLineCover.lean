import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalClosedPointSmoothLine
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalClosedPointNodeLine
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedFieldFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLineClosedPoints

/-! The actual affine marking line cover of a nodal flat curve section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y)

private abbrev W (U : X.affineOpens) := σ ⁻¹ᵁ U.val
private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev R (U : X.affineOpens) := Γ(Y, W σ U)
private abbrev I (U : X.affineOpens) := σ.ker.ideal U
private abbrev hW (U : X.affineOpens) := U.property.preimage σ
private abbrev σU (U : X.affineOpens) := Spec.map (σ.app U.val)

include hσ in
/-- A flat finite type curve with actual nodal field fibres has an affine line
cover on its original closed section, obtained from its actual field fibres. -/
theorem actualNodalSection_lineNeighbourhood_exists
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Y), AtWorstNodal (pullback.snd f v))
    (y : Y) : ∃ V : X.affineOpens, σ y ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
  obtain ⟨U, hy, hU⟩ := actualSection_affineNeighbourhood_exists f σ hσ y
  have hU' : ∀ p : PrimeSpectrum (A U ⧸ I σ U), p.asIdeal.IsMaximal →
      ∃ V : X.affineOpens, V ≤ U ∧
        σ ((actualClosedMarkAffineQuotientIso σ U).inv p).val ∈ V.val ∧
        Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
    intro p hp
    let q := actualClosedMarkAffineQuotient σ U
    let s := Spec.map (CommRingCat.ofHom q.symm.toRingHom) p
    let m := s.asIdeal
    let : p.asIdeal.IsMaximal := hp
    let : m.IsMaximal := Ideal.comap_isMaximal_of_surjective q.symm.toRingHom q.symm.surjective
    let K := R σ U ⧸ m
    let : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let g := Spec.map (f.appLE (W σ U) U.val hU)
    let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
    let ε := actualAffineSectionAugmentation f σ U hU hσ
    have hsec : σU σ U ≫ g = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (R σ U) (A U))) = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ε.commutes))
    obtain ⟨x, hx⟩ := actualAffineSection_closedFibrePoint_exists g (σU σ U) hsec m
    have hFib : AtWorstNodal (pullback.fst i g) :=
      actualAffineMarkedFieldFibre_atWorstNodal f σ U hU i (hNodal K (i ≫ (hW σ U).fromSpec))
    have hs : (hW σ U).fromSpec s = ((actualClosedMarkAffineQuotientIso σ U).inv p).val := by
      change (hW σ U).fromSpec (Spec.map (CommRingCat.ofHom q.symm.toRingHom) p) = _
      rfl
    have hLine : ∃ V : X.affineOpens, V ≤ U ∧ σ ((hW σ U).fromSpec s) ∈ V.val ∧
        Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
      rcases hFib x with hSm | hNd
      · exact actualOriginalClosedMarkLine_ofClosedFibreSmooth f σ hσ U hU m x hSm hx
      · obtain ⟨c⟩ := hNd
        exact actualOriginalClosedMarkLine_ofClosedFibreNode f σ hσ U hU m x c s hx
    rw [hs] at hLine
    exact hLine
  obtain ⟨V, _, hyV, E⟩ := actualClosedMarkLine_coverOfAffineClosedPoints σ U hU' y hy
  exact ⟨V, hyV, E⟩

end WP.AlgebraicGeometry.MarkedCurves
