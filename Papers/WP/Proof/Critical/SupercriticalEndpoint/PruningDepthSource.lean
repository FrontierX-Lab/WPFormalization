import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthOccurrence
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthPathGluing
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot

/-! Appendix Q.3 on the actual tree obtained by cutting all short planar
waists of the original surface. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry
open WP.RandomGeometry.PlanarCut WP.Critical Filter MeasureTheory
open scoped Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) {g n s r : ℕ}

/-- A long simple root path contains an ordered short ancestry tuple in the
original surface. Restriction reglues the omitted waists and keeps original
cusp labels in the resulting pieces. -/
theorem qAncestry_pruning_root_path_mem_event (RG : MulticurveRestrictionGeometry G H T)
    (hg : 17 ≤ g) {δ : ℝ} (X : G.Moduli g n (fun _ => 0))
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (hδ : ∀ e, H.length (f e) ≤ δ) (hplanar : ∀ e, ∃ S, H.planarSide (f e) = some S)
    {root v : Fin (T.cut o).components} (p : (graph (T.cut o)).Walk root v) (hp : p.IsPath)
    (hr : s + 1 ≤ p.length) (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U ∧ root ∉ U)
    (hgen : ∀ c, c ≠ root → (T.cut o).genus c = 0) :
    X ∈ qAncestryClassEvent T g n s δ := by
  obtain ⟨ι, hι⟩ := qAncestry_walk_prefix_edges (T.cut o) p hp hr
  let q := RG.restrictOrbit ι o
  let e := fun j : Fin (s + 1) => f (ι j)
  have hq : T.orbitMem q X e := RG.orbitMem_restrict ι o X f ho
  obtain ⟨R⟩ := RG.cut_restrict ι o
  have hqc (i : Fin (s + 1)) : ∃ U, (T.cut q).IsSide i U := by
    obtain ⟨S, hS⟩ := hplanar (ι i)
    obtain ⟨U, hU, _, _⟩ := (T.planarSide_iff q X e hq (by omega) i S).mp hS
    exact ⟨U, hU⟩
  obtain ⟨Q, hQg⟩ := qAncestry_path_gluing_realization (T.cut o) root p ι hι
    (T.cut_connected o) hcuts hgen (T.cut q) R
    (components_eq_edges_add_one (T.cut q) (T.cut_connected q) hqc)
    (endpoints_ne (T.cut q) hqc)
  apply actual_qAncestry_realization_mem_event T hg X q e hq (fun i => hδ (ι i)) Q
  intro i hi
  exact hQg i (Finset.mem_erase.mp hi).1

/-- The complete original pruning cut has maximum simple root path length
at most `C₀ log(n+2)` outside measurable WP events of vanishing probability. -/
theorem qAncestry_pruning_depth_high_probability (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hdense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ X : G.Moduli (gs i) (ns i) (fun _ => 0), X ∉ E i →
        ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
          (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
          (root : Fin (T.cut o).components),
          (∀ γ, γ ∈ pruningWaists X (qPruningLength (ns i)) ↔ γ ∈ Set.range f) ∧
          (graph (T.cut o)).IsTree ∧ ((Cuts.cut o X f ho).piece root).model.genus = gs i ∧
          ∀ v (p : (graph (T.cut o)).Walk root v), p.IsPath →
            (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2) := by
  let E (i : ℕ) := qAncestryClassEvent T (gs i) (ns i)
    (qPruningDepthCutoff (ns i) C₀ - 1) (qPruningLength (ns i))
  refine ⟨E, fun i => qAncestryClassEvent_measurable T MI _ _ _ _,
    qAncestryClassEvent_probability_tendsto_zero T MI gs ns hg hn hdense C₀ hC₀, ?_⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun i => qPruningLength (ns i)) atTop (𝓝 0) :=
    ((Real.tendsto_log_atTop.comp hnat).inv_tendsto_atTop).comp hn
  have hcollar : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  filter_upwards [hg.eventually_ge_atTop 17, hδ.eventually_lt_const hcollar] with i hi hδi
  intro X hX
  obtain ⟨r, f, o, ho, root, hcover, htree, hcuts, hroot, hgen⟩ :=
    pruning_cut_has_genus_root A T AC Cuts C X (by omega) hδi
  refine ⟨r, f, o, ho, root, hcover, htree, hroot, fun v p hp => ?_⟩
  let R := qPruningDepthCutoff (ns i) C₀
  have hR : 0 < R := Nat.ceil_pos.mpr (mul_pos hC₀
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (ns i)])))
  have hshort : p.length < R := by
    by_contra! hl
    apply hX
    have hr : (R - 1) + 1 ≤ p.length := by omega
    have hmem (e : Fin r) : f e ∈ pruningWaists X (qPruningLength (ns i)) :=
      (hcover (f e)).mpr ⟨e, rfl⟩
    exact qAncestry_pruning_root_path_mem_event T RG hi X o f ho
      (fun e => (mem_pruningWaists.mp (hmem e)).1)
      (fun e => (mem_pruningWaists.mp (hmem e)).2) p hp hr
      (fun e => ⟨(hcuts e).choose, (hcuts e).choose_spec.1, (hcuts e).choose_spec.2.2⟩)
      (fun c hc => ((Cuts.cut o X f ho).genus_eq c).symm.trans (hgen c hc))
  exact (Nat.lt_ceil.mp hshort).le

end WP.V5.EndpointCuts
