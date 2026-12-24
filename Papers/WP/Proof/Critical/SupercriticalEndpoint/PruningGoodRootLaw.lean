import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeExclusion
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningGoodLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSizeArea
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthSource

/-! The intrinsic root-cut exclusion and the branch area bound hold
together on the original sample in Appendix Q.2. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry.PlanarCut WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open scoped BigOperators ENNReal

universe u v w z

/-- At the exact source cutoffs, a surface outside one negligible event has
the complete pruning cut, a bounded area on each nonroot branch and piece,
a logarithmic depth bound and a measured genus-root representation
admitting no small internal cut. -/
theorem pruning_root_and_branch_bounds_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
    let δ := fun i => qPruningLength (ns i)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, ∀ X ∉ E i,
        ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
          (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
          (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
          let R := Cuts.cut o X f ho
          (∀ γ, γ ∈ pruningWaists X (δ i) ↔ γ ∈ range f) ∧ (graph (T.cut o)).IsTree ∧
          (R.piece root).model.genus = gs i ∧
          (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath →
            (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2)) ∧
          (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧ root ∉ side e) ∧
          (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
            ENNReal.ofReal (2 * Real.pi * K i)) ∧
          (∀ j, j ≠ root → (R.piece j).model.surface.area univ ≤
            ENNReal.ofReal (2 * Real.pi * K i)) ∧
          ∃ Q : IntrinsicPiece (A.model (gs i) (ns i) X),
            Q.point '' intrinsicInterior Q.model = pruningPieceInterior R root ∧
            IntrinsicRegionData (A.model (gs i) (ns i) X) Q ∧
            _root_.Topology.IsClosedEmbedding Q.point ∧
            (∀ j, Q.model.curves.length (Q.boundary.curve j) ≤ δ i) ∧
            ExcludesSmallInternalCommonBoundary Q (u i) := by
  dsimp only
  obtain ⟨E, hE, hlim, hgood⟩ :=
    q_pruning_measurable_exclusion A T AC Cuts MI RG gs ns hg hd C₁ c hC₁ hc hcδ
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hg
    filter_upwards [hg.eventually_ge_atTop 1, hd.eventually_ge_atTop 1] with i hgi hratio
    have hpos : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i from hgi)
    have hle : (gs i : ℝ) ≤ ns i := by
      simpa only [one_mul] using (le_div_iff₀ hpos).mp hratio
    exact_mod_cast hle
  let D i := qAncestryClassEvent T (gs i) (ns i)
    (qPruningDepthCutoff (ns i) C₀ - 1) (qPruningLength (ns i))
  have hDlim := qAncestryClassEvent_probability_tendsto_zero T MI gs ns hg hn hd C₀ hC₀
  have hlimSum := hlim.add hDlim
  rw [add_zero] at hlimSum
  refine ⟨fun i => E i ∪ D i, fun i => (hE i).union
    (qAncestryClassEvent_measurable T MI _ _ _ _), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ => measure_union_le _ _)
  filter_upwards [hgood, hg.eventually_ge_atTop 17] with i hi hgi
  intro X hX
  obtain ⟨hQ₁, hQ₄, hcap⟩ := hi.2.2.2 X (fun h => hX (Or.inl h))
  have hg₁ : 1 ≤ gs i := by omega
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hgenus, hother, hsides, hbranch, hpiece⟩ :=
    pruning_cut_has_bounded_branches A T AC Cuts C hg₁ X hi.2.2.1 hcap
  have hmem (e : Fin r) : f e ∈ pruningWaists X (qPruningLength (ns i)) :=
    (hfamily (f e)).mpr (mem_range_self e)
  have hdepth (v : Fin (T.cut o).components) (p : (graph (T.cut o)).Walk root v)
      (hp : p.IsPath) : (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2) := by
    let N := qPruningDepthCutoff (ns i) C₀
    have hN : 0 < N := Nat.ceil_pos.mpr (mul_pos hC₀
      (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (ns i)])))
    have hlt : p.length < N := by
      by_contra! hlong
      have hr : (N - 1) + 1 ≤ p.length := by omega
      apply hX
      exact Or.inr (qAncestry_pruning_root_path_mem_event T RG hgi X o f ho
        (fun e => (mem_pruningWaists.mp (hmem e)).1)
        (fun e => (mem_pruningWaists.mp (hmem e)).2) p hp hr
        (fun e => ⟨side e, (hsides e).1, (hsides e).2.2⟩)
        (fun j hj => ((Cuts.cut o X f ho).genus_eq j).symm.trans (hother j hj)))
    exact (Nat.lt_ceil.mp hlt).le
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hgenus, hdepth, hsides, hbranch, hpiece, ?_⟩
  exact exists_native_pruning_root_without_small_internal_cut A T AC Cuts hg₁ ho root side
    (fun e => (hsides e).1) (fun e => (hsides e).2.2) hi.1.le hi.2.1
    (fun γ hγ => (hfamily γ).mp hγ)
    (fun e => (mem_pruningWaists.mp (hmem e)).1) hQ₁ hQ₄

end WP.V5.EndpointCuts
