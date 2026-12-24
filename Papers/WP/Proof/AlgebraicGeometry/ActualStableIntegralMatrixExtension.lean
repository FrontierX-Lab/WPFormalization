import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedDenseExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerNormalizedMatrix

/-! The valuative extension problem reduces to the integrality of
canonical columns. Test the two degrees on simultaneous matrix records. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g n d : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "t" => Spec.algebraMap R K
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t

/-- Entrywise integrality in all sufficiently large degrees. -/
def stableTransportIntegral (a : U ≅ W) : Prop :=
  ∃ m : ℕ, ∀ d, m ≤ d → ∀ (u : ActualStablePowerColumns F d)
    (v : ActualStablePowerColumns G d) i j,
      actualStablePowerNormalizedMatrix F G u v a i j ∈ Set.range (algebraMap R K)

private theorem liftMatrix (a : U ≅ W)
    (u : ActualStablePowerColumns F d) (v : ActualStablePowerColumns G d)
    (h : ∀ i j, actualStablePowerNormalizedMatrix F G u v a i j ∈
      Set.range (algebraMap R K)) :
    ∃ M : Matrix (Fin v.count) (Fin u.count) R,
      actualMarkedMatrixRecords F G u.sections v.sections a (M.map (Algebra.ofId R K)) := by
  choose m hm using h
  refine ⟨Matrix.of m, ?_⟩
  have he : (Matrix.of m).map (Algebra.ofId R K) =
      actualStablePowerNormalizedMatrix F G u v a := Matrix.ext hm
  rw [he]
  exact actualStablePowerNormalizedMatrix_records F G u v a

theorem exists_markedExtension_of_stableTransportIntegral
    [IsDomain R] [IsFractionRing R K] [Algebra ℂ R] {k l : ℕ}
    (hr : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F k)
    (hG : ActualStablePowerPresentations G l) (a : U ≅ W)
    (ha : stableTransportIntegral F G a) (hb : stableTransportIntegral G F a.symm) :
    ∃ b, markedIsoRestriction F G t b = a.hom := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨d, e, u, v, u', v', hd, he, hrec⟩ :=
    exists_actualStablePowerMatrixReconstruction.{0} F G hr hF hG (max i j)
  obtain ⟨M, hM⟩ := liftMatrix F G a u v (hi d ((le_max_left _ _).trans hd) u v)
  obtain ⟨N, hN⟩ := liftMatrix G F a.symm v u (hj d ((le_max_right _ _).trans hd) v u)
  obtain ⟨M', hM'⟩ := liftMatrix F G a u' v' (hi e ((le_max_left _ _).trans (hd.trans he)) u' v')
  obtain ⟨N', hN'⟩ := liftMatrix G F a.symm v' u'
    (hj e ((le_max_right _ _).trans (hd.trans he)) v' u')
  let Y (T : Type) [CommRing T] [Algebra R T] :=
    { z : cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily G (Spec.algebraMap R T) //
      actualMarkedMatrixRecords F G u.sections v.sections z (M.map (Algebra.ofId R T)) ∧
      actualMarkedMatrixRecords G F v.sections u.sections z.symm (N.map (Algebra.ofId R T)) ∧
      actualMarkedMatrixRecords F G u'.sections v'.sections z (M'.map (Algebra.ofId R T)) ∧
      actualMarkedMatrixRecords G F v'.sections u'.sections z.symm (N'.map (Algebra.ofId R T)) }
  let w : Y K := ⟨a, hM, hN, hM', hN'⟩
  obtain ⟨z, hz, hz'⟩ := hrec R Y (fun T _ _ _ => Algebra.ofId R T) (fun _ _ _ x => x.val)
    (fun y hy => IsFractionRing.injective R K ((hy K w).trans (map_zero _).symm))
    ⟨M, N, fun _ _ _ x => x.property.1, fun _ _ _ x => x.property.2.1⟩
    ⟨M', N', fun _ _ _ x => x.property.2.2.1, fun _ _ _ x => x.property.2.2.2⟩
  let _ : IsDominant t := dominant_fractionSpec R K
  have hc : Spec.algebraMap R R = 𝟙 _ := Spec.map_id _
  exact markedIsoRestriction_of_unmarked F G t a.hom _ hc _ rfl
    (actualSpecMap_algHom_over (Algebra.ofId R K)) z hz (hz' K w)

end WP.AlgebraicGeometry.MarkedCurves
