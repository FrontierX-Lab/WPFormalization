import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningGoodRootLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalRatio
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootExclusion
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootPantsLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSequence

/-! The geometric input to Q.5 holds simultaneously on all actual pruning pieces. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.EndpointWaists WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open scoped BigOperators ENNReal

universe u v w z

/-- Every actual pruning piece has short geodesic boundary and an
internal common-boundary infimum at least `u` on one original WP event.
On the root use the native measured representation of the same
interior. On each nonroot component use the actual cut piece. -/
theorem pruning_all_pieces_internal_ratio_high_probability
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
    let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
    let δ := fun i => qPruningLength (ns i)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, u i ∈ Ioc 0 1 ∧ δ i ∈ Ioc 0 (2 * Real.arsinh 1) ∧
        ∀ X ∉ E i,
          ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
            (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components)
            (Q : Fin (T.cut o).components → IntrinsicPiece (A.model (gs i) (ns i) X)),
            let R := Cuts.cut o X f ho
            (∀ γ, γ ∈ pruningWaists X (δ i) ↔ γ ∈ range f) ∧
            (graph (T.cut o)).IsTree ∧
            (∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath →
              (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2)) ∧
            ∀ j,
              (Q j).point '' intrinsicInterior (Q j).model = pruningPieceInterior R j ∧
              IntrinsicRegionData (A.model (gs i) (ns i) X) (Q j) ∧
              _root_.Topology.IsClosedEmbedding (Q j).point ∧
              (∀ k, (Q j).model.curves.length ((Q j).boundary.curve k) ≤ δ i) ∧
              ENNReal.ofReal (u i) ≤ internalCommonBoundaryInfimum (Q j) := by
  classical
  dsimp only
  let u i := qWaistRatio (gs i) (ns i) C₁ c
  let δ i := qPruningLength (ns i)
  let K i := qWaistCutoff (gs i) (ns i) C₁
  obtain ⟨E, hE, hlim, hgood⟩ :=
    pruning_root_and_branch_bounds_high_probability A T AC Cuts C MI RG
      gs ns hg hd C₀ C₁ c hC₀ hC₁ hc hcδ
  let F i := qTooFewPantsEvent H (gs i) (ns i)
  have hlimF : Tendsto (fun i => wpProbability G (gs i) (ns i) (F i)) atTop (nhds 0) :=
    dense_tendsto_zero_of_genus_indexed (fun g n => wpProbability G g n (qTooFewPantsEvent H g n))
      (fun n hn => qTooFewPantsEvent_probability_tendsto_zero H T C MI n hn) gs ns hg hd
  have hlimSum := hlim.add hlimF
  rw [add_zero] at hlimSum
  refine ⟨fun i => E i ∪ F i, fun i => (hE i).union (qTooFewPantsEvent_measurable H _ _), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ => measure_union_le _ _)
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hg
    filter_upwards [hg.eventually_ge_atTop 1, hd.eventually_ge_atTop 1] with i hgi hratio
    have hpos : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i from hgi)
    exact_mod_cast (show (gs i : ℝ) ≤ ns i by simpa using (le_div_iff₀ hpos).mp hratio)
  have hL := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hn))
  have hw : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  filter_upwards [hgood, hg.eventually_ge_atTop 1, hn.eventually_ge_atTop 2,
    hL.eventually_ge_atTop (1 : ℝ), hL.eventually_gt_atTop (2 * Real.arsinh 1)⁻¹]
    with i hi hgi hni hL₁ hLw
  let L := Real.log ((ns i : ℝ) + 2)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hδ₀ : 0 < δ i := inv_pos.mpr hL₀
  have hδw : δ i < 2 * Real.arsinh 1 := (inv_lt_comm₀ hL₀ hw).mpr hLw
  have hx := general_planar_saddle_mem (gs i) (ns i) hgi hni
  have hε₀ : 0 < denseEpsilon (gs i) (ns i) :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hε₁ : denseEpsilon (gs i) (ns i) ≤ 1 :=
    sub_le_self _ (div_nonneg hx.1.le Analysis.xCritical_pos_parameter.le)
  have hK₁ : 1 ≤ K i := by
    apply (le_div_iff₀ hε₀).mpr
    rw [one_mul]
    exact hε₁.trans (one_le_mul_of_one_le_of_one_le (by linarith) hL₁)
  have hK₀ : 0 < K i := zero_lt_one.trans_le hK₁
  have hu₀ : 0 < u i := div_pos (mul_pos hc hδ₀) hK₀
  have hu₁ : u i ≤ 1 := by
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hc₁ : c ≤ 1 := (le_mul_of_one_le_left hc.le hπ).trans hcδ.le
    apply (div_le_iff₀ hK₀).mpr
    calc
      c * δ i ≤ 1 * 1 := mul_le_mul hc₁ (inv_le_one_of_one_le₀ hL₁) hδ₀.le zero_le_one
      _ ≤ 1 * K i := by simpa using hK₁
  have hsmall : u i * (2 * Real.pi * K i) ≤ δ i := by
    have hEq : u i * (2 * Real.pi * K i) = (2 * Real.pi * c) * δ i := by
      change c * δ i / K i * (2 * Real.pi * K i) = _
      field_simp [hK₀.ne']
    rw [hEq]
    exact mul_le_of_le_one_left hδ₀.le hcδ.le
  refine ⟨⟨hu₀, hu₁⟩, ⟨hδ₀, hδw.le⟩, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, _, hdepth, hsides, _, harea,
    Qroot, hrootImage, hrootRegion, hrootEmb, hrootLength, hrootCut⟩ :=
    hi X (fun he => hX (Or.inl he))
  let R := Cuts.cut o X f ho
  have hcover γ (hγ : γ ∈ pruningWaists X (δ i)) : γ ∈ range f := (hfamily γ).mp hγ
  have hrank : 2 ≤ r := qPruning_rank_ge_two_of_not_mem_qTooFewPantsEvent H X
    (fun h => hX (Or.inr h)) f hcover
  have hcuts e : ∃ U, (T.cut o).IsSide e U := ⟨side e, (hsides e).1⟩
  have hgen j (hj : j ≠ root) : (T.cut o).genus j = 0 := by
    obtain ⟨e, he, _⟩ := root_branch_partition (T.cut o) (T.cut_connected o) root j side
      (fun e => (hsides e).1) (fun e => (hsides e).2.2) hj.symm
    exact planar_side_genus_zero (T.cut o) (T.cut_connected o) hcuts e (side e)
      (hsides e).1 (hsides e).2.1 j he.2
  let Q j := if j = root then Qroot else R.piece j
  refine ⟨r, f, o, ho, root, Q, hfamily, htree, hdepth, fun j => ?_⟩
  by_cases hj : j = root
  · subst j
    have hQ : Q root = Qroot := ite_eq_left rfl
    rw [hQ]
    exact ⟨hrootImage, hrootRegion, hrootEmb, hrootLength,
      ofReal_le_internalCommonBoundaryInfimum Qroot hu₀.le hrootCut⟩
  · have hQ : Q j = R.piece j := ite_eq_right hj
    rw [hQ]
    refine ⟨rfl, Cuts.region o X f ho j,
      planar_cut_piece_closed_embedding A T AC Cuts ho j hcuts, ?_, ?_⟩
    · intro k
      rw [← (R.piece j).length_preserved, R.boundary_eq, A.length_eq]
      exact (mem_pruningWaists.mp ((hfamily _).mpr (mem_range_self _))).1
    · apply ofReal_le_internalCommonBoundaryInfimum_of_area_and_length (R.piece j)
        hu₀.le hK₀.le hsmall (harea j hj)
      intro γ hs hint
      exact lt_of_not_ge (not_short_simple_in_pruning_nonroot_of_two_edges A T AC Cuts ho
        RG hgi hrank hcuts hgen j hj hcover γ hs hint)

end WP.V5.EndpointCuts
