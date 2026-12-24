import Papers.WP.Proof.Local.GenuineCutModuli.ActualEmptyPantsRefinement
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroLabelDictionary
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalEstimate

/-! The rank-zero case of both relative orbit fields on the physical complement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.DenseGeometry.LengthSimplex
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.GenuineChildCut
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)

theorem conditional_empty_simplex_value {g N k : ℕ} (hg : Stable g N) (hN : 1 ≤ N)
    (a : T.Orbit g N 0) (hk : k ≤ N) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i)
    (b : ℝ) (hb : 0 ≤ b) :
    conditionalComplementOrbitIntegral T a hk s b = 1 := by
  let L := activeBoundaryLengths hk s
  have hL := activeBoundaryLengths_nonneg hk s hs
  let D := emptyCutDescriptor g N
  have hD : T.cut a = D := eq_emptyCutDescriptor _ (T.cut_connected a) (T.cut_euler a)
  have hv := actual_cusp_volume_positive P G g N hg hN
  have hp : 0 < wpVolume G g N L := hv.trans_le (by
    simpa only [one_mul] using (le_div_iff₀ hv).mp
      (geometric_boundary_majorant_nonempty P G g N hg hN L hL).1)
  have hv' (c : Fin D.components) (x : Fin 0 → ℝ) :
      wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D L x c) =
      wpVolume G g N L := by
    let e : Fin (D.boundaryCount c) ≃ Fin N :=
      (Fintype.equivFin (D.Boundary c)).symm.trans (emptyCutCuspBoundaryEquiv g N c).symm
    have hl : markedLengths D L x c = L ∘ e := by
      funext i
      unfold markedLengths
      change _ = L ((emptyCutCuspBoundaryEquiv g N c).symm
        ((Fintype.equivFin (D.Boundary c)).symm i))
      cases (Fintype.equivFin (D.Boundary c)).symm i with
      | inl j => rfl
      | inr j => exact j.val.1.elim0
    have hst : Stable g (D.boundaryCount c) := by
      rw [show D.boundaryCount c = N from emptyCutDescriptor_boundaryCount g N c]
      exact hg
    change wpVolume G g _ _ = _
    rw [hl]
    exact (WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g _ (L ∘ e) hst
      (fun i => hL (e i))).trans ((boundaryVolumeModel_reindex P g _ _ L e).trans
        (WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g N L hg hL).symm)
  have hS : simplex 0 b = univ := by
    ext x
    simp [simplex, hb]
  have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
    simp
  have hC : T.coefficient a = 1 := by
    rw [MulticurveTopology.coefficient, orientationStabilizerIndex_rank_zero,
      Nat.cast_one, inv_one]
  unfold conditionalComplementOrbitIntegral
  rw [hD]
  change T.coefficient a * ENNReal.ofReal (∫ x : Fin 0 → ℝ in simplex 0 b,
    ((∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D L x c)) /
      wpVolume G g N L) * ∏ i, x i) = 1
  have hP (x : Fin 0 → ℝ) :
      (∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D L x c)) =
        wpVolume G g N L := by
    simp_rw [hv']
    change (∏ _ : Fin 1, wpVolume G g N L) = _
    exact Fin.prod_univ_one _
  simp_rw [hP, div_self hp.ne']
  simp [hC, hS, hvol, Measure.real]

variable {T} {A : AmbientRealization H} (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)

include hg in
theorem fixed_border_empty_orbit_law (hk : 1 ≤ k) (s : PositiveOldLengths k)
    (glue : G.Moduli g (n - k) (markedComplementLengths hn s) → FixedBorderPantsPoint o)
    (a : T.Orbit g (n - k) 0) (b : ℝ) :
    Measurable (fun Y => fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b) ∧
    (0 ≤ b → (∫⁻ Y, fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b
      ∂markedComplementWP hn s) =
      conditionalComplementOrbitIntegral T a (show k ≤ n - k by omega) s.val b) := by
  by_cases hb : 0 ≤ b
  · have hprob := markedComplementWP_isProbabilityMeasure (G := G) (g := g) hg hn s hk
    simp_rw [fun Y => fixed_border_orbit_empty_count AC Cuts o hn (glue Y) a b hb]
    rw [conditional_empty_simplex_value T (by unfold Stable; omega) (by omega)
      a _ s.val (fun i => (s.property i).le) b hb]
    exact ⟨measurable_const, fun _ => by simp⟩
  · have he (Y) : fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b = 0 := by
      unfold fixedBorderOrbitSimplexCount
      simp [hb]
    simp_rw [he]
    exact ⟨measurable_const, fun h => (hb h).elim⟩

end WP.V5.Stage1.LiteralCutTransplant
