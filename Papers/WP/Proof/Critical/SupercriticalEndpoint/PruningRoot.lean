import Papers.WP.Proof.Critical.SupercriticalEndpoint.PrunedCutExclusion
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualRootedCutCode
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! The finite family of all short planar waists and its genus-bearing piece
in the original surface of Appendix Q.2. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.V5.CommonBoundary WP.V5.EndpointWaists
open scoped BigOperators
open WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.DenseAllrCutCode
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {g n : ℕ}

/-- Every original primitive planar waist at or below the pruning scale. -/
def pruningWaists (X : G.Moduli g n (fun _ => 0)) (δ : ℝ) :
    Finset (H.Primitive g n X) := by
  classical
  exact (H.shortPrimitive X δ).filter (fun γ => ∃ S, H.planarSide γ = some S)

theorem mem_pruningWaists {X : G.Moduli g n (fun _ => 0)} {δ : ℝ}
    {γ : H.Primitive g n X} :
    γ ∈ pruningWaists X δ ↔ H.length γ ≤ δ ∧ ∃ S, H.planarSide γ = some S := by
  classical
  rw [pruningWaists, Finset.mem_filter, H.mem_shortPrimitive]

/-- Cut along the complete pruning family. The resulting intrinsic root has
the original genus and all other cut pieces are planar. -/
theorem pruning_cut_has_genus_root
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (X : G.Moduli g n (fun _ => 0))
    (hg : 1 ≤ g) {δ : ℝ} (hδ : δ < 2 * Real.arsinh 1) :
    ∃ (r : ℕ) (f : Fin r → H.Primitive g n X)
      (o : T.Orbit g n r) (ho : T.orbitMem o X f)
      (root : Fin (T.cut o).components),
      (∀ γ, γ ∈ pruningWaists X δ ↔ γ ∈ Set.range f) ∧
      (graph (T.cut o)).IsTree ∧
      (∀ i, ∃ U, (T.cut o).IsSide i U ∧ (T.cut o).SideGenus U 0 ∧ root ∉ U) ∧
      ((Cuts.cut o X f ho).piece root).model.genus = g ∧
      ∀ c, c ≠ root → ((Cuts.cut o X f ho).piece c).model.genus = 0 := by
  classical
  let F := pruningWaists (H := H) X δ
  let e := (Fintype.equivFin {γ // γ ∈ F}).symm
  let f := fun i => (e i).val
  have hmem (i) : f i ∈ F := (e i).property
  have hlen (i) : H.length (f i) < 2 * Real.arsinh 1 :=
    (mem_pruningWaists.mp (hmem i)).1.trans_lt hδ
  have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hs i : H.simple (f i) := C.shortPrimitive_simple _ (hlen i)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X f hi hs (fun i j hij =>
    C.shortSimple_disjoint _ _ (hi.ne hij) (hs i) (hs j) (hlen i) (hlen j))
  have hp (i) : ∃ S, (T.cut o).PlanarSide i S := by
    obtain ⟨S, hS⟩ := (mem_pruningWaists.mp (hmem i)).2
    exact ⟨S, (T.planarSide_iff o X f ho hg i S).mp hS⟩
  let k := fun i => (hp i).choose.card
  let O : GeneralPlanarOrbit T g n _ k := ⟨o, fun i => ⟨_, (hp i).choose_spec, rfl⟩⟩
  let root := actualGenusRoot T hg O
  have hroot := actualGenusRoot_spec T hg O
  have hcuts (i) : ∃ U, (T.cut o).IsSide i U :=
    ⟨(hp i).choose_spec.choose, (hp i).choose_spec.choose_spec.1⟩
  refine ⟨_, f, o, ho, root, ?_, graph_isTree _ (T.cut_connected o) hcuts, ?_, ?_, ?_⟩
  · intro γ
    constructor
    · intro hγ
      exact ⟨e.symm ⟨γ, hγ⟩, congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγ⟩)⟩
    · rintro ⟨i, rfl⟩
      exact hmem i
  · intro i
    obtain ⟨_, U, hU, hgen, _⟩ := hp i
    refine ⟨U, hU, hgen, ?_⟩
    intro h
    have hz := planar_side_genus_zero _ (T.cut_connected o) hcuts i U hU hgen root h
    exact (Nat.ne_of_gt hg) (hroot.1.symm.trans hz)
  · rw [(Cuts.cut o X f ho).genus_eq]
    exact hroot.1
  · intro c hc
    rw [(Cuts.cut o X f ho).genus_eq]
    exact hroot.2 c hc

/-- Every nonroot piece belongs to exactly one planar side whose boundary
edge is incident to the root. These sides index the maximal branches. -/
theorem root_branch_partition {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (root v : Fin D.components)
    (side : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (side e))
    (hroot : ∀ e, root ∉ side e) (hv : root ≠ v) :
    ∃! e : Fin r, (D.edgeVertex (e, 0) = root ∨ D.edgeVertex (e, 1) = root) ∧ v ∈ side e := by
  obtain ⟨p, hp⟩ := (graph_connected D hc root v).exists_isPath
  cases p with
  | nil => exact (hv rfl).elim
  | cons hab p =>
    rename_i b
    have hnot := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    have htail (f : Fin r)
        (hf : D.edgeVertex (f, 0) = root ∨ D.edgeVertex (f, 1) = root) :
        b ∈ side f ↔ v ∈ side f := by
      have havoid : edgePair D f ∉ p.edges := by
        intro h
        change s(D.edgeVertex (f, 0), D.edgeVertex (f, 1)) ∈ p.edges at h
        rcases hf with hf | hf
        · exact hnot (hf ▸ p.fst_mem_support_of_mem_edges h)
        · exact hnot (hf ▸ p.snd_mem_support_of_mem_edges h)
      exact mem_iff_of_reachable_delete D f _ (hside f) (p.toDeleteEdge _ havoid).reachable
    obtain ⟨_, e, he⟩ := hab
    have heRoot := he.imp And.left And.left
    have heIn : b ∈ side e := by
      have hx := side_crossing D e _ (hside e)
      have ha := hroot e
      rcases he with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, h1] at hx
        exact hx.elim (fun h => (ha h.1).elim) (fun h => h.1)
      · rw [h0, h1] at hx
        exact hx.elim (fun h => h.1) (fun h => (ha h.1).elim)
    refine ⟨e, ⟨heRoot, (htail e heRoot).mp heIn⟩, ?_⟩
    rintro f ⟨hfRoot, hfIn⟩
    by_contra hne
    have hb := (htail f hfRoot).mpr hfIn
    have hiff := side_mem_iff_of_ne D f e _ (hside f) (fun h => hne h.symm)
    rcases he with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0, h1] at hiff
      exact hroot f (hiff.mpr hb)
    · rw [h0, h1] at hiff
      exact hroot f (hiff.mp hb)

/-- A planar side is contained in the branch of a unique root-adjacent
waist. In particular, only the root-adjacent sides are maximal. -/
theorem side_subset_root_branch {n r : ℕ} (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (root : Fin D.components)
    (side : Fin r → Finset (Fin D.components)) (hside : ∀ e, D.IsSide e (side e))
    (hroot : ∀ e, root ∉ side e) (q : Fin r) :
    ∃! e : Fin r, (D.edgeVertex (e, 0) = root ∨ D.edgeVertex (e, 1) = root) ∧ side q ⊆ side e := by
  obtain ⟨v, hv⟩ := (hside q).1
  have hvroot : root ≠ v := fun h => hroot q (h.symm ▸ hv)
  obtain ⟨e, ⟨he, hve⟩, huniq⟩ := root_branch_partition D hc root v side hside hroot hvroot
  refine ⟨e, ⟨he, ?_⟩, fun f hf => huniq f ⟨hf.1, hf.2 hv⟩⟩
  intro w hw
  have hp := (hside q).2.2.2.1.2 v hv w hw
  induction hp with
  | refl => exact hve
  | tail _ hadj ih =>
    obtain ⟨ha, hb, f, hf⟩ := hadj
    have hne : f ≠ e := by
      rintro rfl
      apply hroot q
      rcases hf with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;>
        rcases he with he | he
      · exact (h0.symm.trans he) ▸ ha
      · exact (h1.symm.trans he) ▸ hb
      · exact (h0.symm.trans he) ▸ hb
      · exact (h1.symm.trans he) ▸ ha
    have hiff := side_mem_iff_of_ne D e f _ (hside e) hne
    rcases hf with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rw [h0, h1] at hiff
    · exact hiff.mp (ih ha)
    · exact hiff.mpr (ih ha)

/-- No waist in the pruning family can have its whole trace internal to
the complement of the complete pruning cut. -/
theorem not_short_planar_of_trace_subset_pruning_complement
    (A : AmbientRealization H) {X : G.Moduli g n (fun _ => 0)} {δ : ℝ} {r : ℕ}
    (f : Fin r → H.Primitive g n X)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ Set.range f)
    (γ : H.Primitive g n X)
    (htrace : (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆ cutComplement A f) :
    γ ∉ pruningWaists X δ := by
  intro hγ
  obtain ⟨i, rfl⟩ := hcover γ hγ
  let B := A.model g n X
  let β := A.primitiveEquiv g n X (f i)
  have hne : (B.curves.trace β).Nonempty := (Set.range_nonempty _).image _
  obtain ⟨x, hx⟩ := hne
  exact htrace hx i hx

/-- Once the filled cut has both ambient area bounds, exclusion of Q.1
and Q.4 rules out an internal cut of the pruning complement. -/
theorem no_internal_common_boundary_of_pruning_exclusions
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {X : G.Moduli g n (fun _ => 0)} {r m : ℕ} (hg : 1 ≤ g) (hm : 0 < m)
    (pruning : Fin r → H.Primitive g n X) (f : Fin m → H.Primitive g n X)
    {K u δ : ℝ} (hu : 0 ≤ u) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ range pruning)
    (hi : Function.Injective f)
    (hs : ∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e)))
    (hd : ∀ e j, e ≠ j → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f j))))
    (hint : ∀ e, (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)) ⊆
      cutComplement A pruning)
    (hphysical : PhysicalCommonBoundary A f)
    (harea : ∀ M : ConnectedComponents (cutComplement A f),
      (∑ e, H.length (f e)) ≤ u *
        ((A.model g n X).surface.area (physicalComponentRegion A f M)).toReal)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u) : False := by
  obtain ⟨_, e, S, hS, _, hshort⟩ :=
    short_waist_of_common_boundary A T AC Cuts hg hm f hi hs hd hphysical hu hδ harea hQ₁ hQ₄
  exact not_short_planar_of_trace_subset_pruning_complement A pruning hcover (f e) (hint e)
    (mem_pruningWaists.mpr ⟨hshort.le, S, hS⟩)

end WP.V5.EndpointCuts
