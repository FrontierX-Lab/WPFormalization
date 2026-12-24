import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSize
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRoot
import Papers.WP.Proof.Spectral.Supercritical.OriginalBranchArea.Dictionary

/-! Consequences of the Q.2 cap-size event for the same original cut. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts

open Set WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.SourceBranchArea
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- On the complement of the oversized-cap event, every planar branch and
each nonroot piece of this pruning cut have area at most (2\pi K). -/
theorem qPruning_branch_and_piece_area_le
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    {g n r : ℕ} (hg : 1 ≤ g) {X : G.Moduli g n (fun _ => 0)}
    {f : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (ho : T.orbitMem o X f)
    (R : CutComponentRealization A T o X f ho) {K δ : ℝ}
    (hshort : ∀ e, H.length (f e) ≤ δ)
    (hcap : X ∉ qOversizedCapEvent H g n K δ)
    (root : Fin (T.cut o).components)
    (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e))
    (hplanar : ∀ e, (T.cut o).SideGenus (side e) 0)
    (hroot : ∀ e, root ∉ side e) :
    (∀ e, (∑ c ∈ side e, (R.piece c).model.surface.area Set.univ) ≤
      ENNReal.ofReal (2 * Real.pi * K)) ∧
    ∀ c, c ≠ root → (R.piece c).model.surface.area Set.univ ≤
      ENNReal.ofReal (2 * Real.pi * K) := by
  have hsize (e : Fin r) : (((T.cut o).cuspSet (side e)).card : ℝ) ≤ K := by
    by_contra! h
    have hs : H.planarSide (f e) = some ((T.cut o).cuspSet (side e)) :=
      (T.planarSide_iff o X f ho hg e _).mpr ⟨side e, hside e, hplanar e, rfl⟩
    exact hcap ((mem_qOversizedCapEvent_iff H X K δ).mpr ⟨f e, hshort e, _, hs, h⟩)
  have harea (e : Fin r) :
      (∑ c ∈ side e, (R.piece c).model.surface.area Set.univ) ≤
        ENNReal.ofReal (2 * Real.pi * K) := by
    rw [actual_original_planar_branch_area A T o X f ho R e _ (hside e) (hplanar e)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by linarith [hsize e]) (by positivity))
  refine ⟨harea, ?_⟩
  intro c hc
  obtain ⟨e, ⟨_, hce⟩, _⟩ :=
    root_branch_partition (T.cut o) (T.cut_connected o) root c side hside hroot hc.symm
  exact (Finset.single_le_sum (f := fun j => (R.piece j).model.surface.area Set.univ)
    (fun _ _ => bot_le) hce).trans (harea e)

/-- The complete pruning cut on a surface outside the oversized-cap event
has the stated root, branch and piece area bounds. -/
theorem pruning_cut_has_bounded_branches
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) {g n : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    {K δ : ℝ} (hδ : δ < 2 * Real.arsinh 1) (hcap : X ∉ qOversizedCapEvent H g n K δ) :
    ∃ (r : ℕ) (f : Fin r → H.Primitive g n X)
      (o : T.Orbit g n r) (ho : T.orbitMem o X f)
      (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
      let R := Cuts.cut o X f ho
      (∀ γ, γ ∈ pruningWaists X δ ↔ γ ∈ range f) ∧ (graph (T.cut o)).IsTree ∧
      ((R.piece root).model.genus = g) ∧
      (∀ c, c ≠ root → (R.piece c).model.genus = 0) ∧
      (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧ root ∉ side e) ∧
      (∀ e, (∑ c ∈ side e, (R.piece c).model.surface.area univ) ≤
        ENNReal.ofReal (2 * Real.pi * K)) ∧
      ∀ c, c ≠ root → (R.piece c).model.surface.area univ ≤
        ENNReal.ofReal (2 * Real.pi * K) := by
  classical
  obtain ⟨r, f, o, ho, root, hfamily, htree, hsides, hgenus, hnonroot⟩ :=
    pruning_cut_has_genus_root A T AC Cuts C X hg hδ
  choose side hside hplanar hroot using hsides
  have hshort (e : Fin r) : H.length (f e) ≤ δ :=
    (mem_pruningWaists.mp ((hfamily (f e)).mpr (mem_range_self e))).1
  obtain ⟨hbranch, hpiece⟩ := qPruning_branch_and_piece_area_le A T hg ho
    (Cuts.cut o X f ho) hshort hcap root side hside hplanar hroot
  exact ⟨r, f, o, ho, root, side, hfamily, htree, hgenus, hnonroot,
    fun e => ⟨hside e, hplanar e, hroot e⟩, hbranch, hpiece⟩

end WP.V5.EndpointCuts
