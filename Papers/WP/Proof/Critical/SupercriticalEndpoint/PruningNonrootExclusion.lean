import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootIdentification
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootPlanar
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesTopology

/-! Short simple geodesics are excluded from actual planar pruning pieces
when at least two original cuffs distinguish the coarse vertex labels. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.CommonBoundary
open WP.Critical.ShortConfiguration

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {f : Fin r → H.Primitive g n X}
  {o : T.Orbit g n r} (ho : T.orbitMem o X f)

private theorem not_short_simple_ambient_in_pruning_nonroot_of_two_edges
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g) (hr : 2 ≤ r)
    (hcuts : ∀ i, ∃ U, (T.cut o).IsSide i U) {root : Fin (T.cut o).components}
    (hgen : ∀ c, c ≠ root → (T.cut o).genus c = 0) (c : Fin (T.cut o).components) (hc : c ≠ root)
    {δ : ℝ} (hcover : ∀ γ ∈ pruningWaists X δ, γ ∈ range f)
    (γ : H.Primitive g n X) (hs : H.simple γ) (hlen : H.length γ ≤ δ)
    (hint : (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆
      pruningPieceInterior (Cuts.cut o X f ho) c) : False := by
  let τ : Fin (r + 1) → H.Primitive g n X := Fin.cons γ f
  have hi (i : Fin r) : Disjoint (pruningTrace A τ 0) (pruningTrace A τ i.succ) := by
    apply Set.disjoint_left.mpr
    intro x hx hxi
    have h := hint hx
    rw [pruningPieceInterior, (Cuts.cut o X f ho).image_eq] at h
    exact h.choose i hxi
  have hne (i : Fin r) : γ ≠ f i := by
    intro he
    have h := hi i
    change Disjoint (pruningTrace A τ 0) (pruningTrace A f i) at h
    have ht : pruningTrace A τ 0 = pruningTrace A f i := by simp [τ, pruningTrace, he]
    exact (primitive_trace_nonempty (A.model g n X) _).ne_empty (disjoint_self.mp (ht ▸ h))
  have hinj : Function.Injective τ := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · exact fun h => (hne j h).elim
    · exact fun h => (hne i h.symm).elim
    · exact fun h => congrArg Fin.succ ((T.orbit_injective o X f ho) h)
  have hτs (i : Fin (r + 1)) : H.simple (τ i) :=
    Fin.cases hs (T.orbit_simple o X f ho) i
  have hτd (i j : Fin (r + 1)) : i ≠ j → T.disjoint (τ i) (τ j) := by
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · exact fun _ => (AC.disjoint_iff g n X _ _ (hne j)).mpr (hi j)
    · exact fun _ => (AC.disjoint_iff g n X _ _ (hne i).symm).mpr (hi i).symm
    · exact fun h => T.orbit_disjoint o X f ho i j (fun he => h (congrArg Fin.succ he))
  obtain ⟨p, hp, _⟩ := T.orbit_partition X τ hinj hτs hτd
  have heq : RG.restrictOrbit (Fin.succEmb r) p = o :=
    (T.orbit_partition X f (T.orbit_injective o X f ho) (T.orbit_simple o X f ho)
      (T.orbit_disjoint o X f ho)).unique (RG.orbitMem_restrict (Fin.succEmb r) p X τ hp) ho
  obtain ⟨R⟩ : Nonempty ((T.cut p).Gluing (Fin.succEmb r) (T.cut o)) := by
    rw [← heq]
    exact RG.cut_restrict (Fin.succEmb r) p
  have hpar := pruningRefinementParent_eq_gluing_of_two_edges (ho := ho) (hp := hp) AC Cuts
    R hr hcuts c hint
  have hnew := pruning_extra_edge_physical_parent (ho := ho) (hp := hp) AC Cuts c hint 0
  have hmap : R.vertexMap ((T.cut p).edgeVertex (0, 0)) = c := (hpar _).symm.trans hnew
  obtain ⟨S, hS⟩ := qPruning_forgotten_edge_planar R 0 qPruning_succEmb_missing_zero
    (T.cut_connected p) (T.cut_connected o) hcuts root hgen (hmap.symm ▸ hc)
  have hplanar : H.planarSide γ = some S := (T.planarSide_iff p X τ hp hg 0 S).mpr hS
  obtain ⟨i, h⟩ := hcover γ (mem_pruningWaists.mpr ⟨hlen, S, hplanar⟩)
  exact hne i h.symm

/-- The intrinsic short simple closed geodesics of every nonroot piece are
excluded by the exact complete pruning catalogue, at rank at least two. -/
theorem not_short_simple_in_pruning_nonroot_of_two_edges
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g) (hr : 2 ≤ r)
    (hcuts : ∀ i, ∃ U, (T.cut o).IsSide i U) {root : Fin (T.cut o).components}
    (hgen : ∀ c, c ≠ root → (T.cut o).genus c = 0) (c : Fin (T.cut o).components) (hc : c ≠ root)
    {δ : ℝ} (hcover : ∀ γ ∈ pruningWaists X δ, γ ∈ range f) :
    let Q := (Cuts.cut o X f ho).piece c
    ∀ β : Q.model.curves.Primitive, SimpleTrace Q.model β →
      Q.model.curves.trace β ⊆ intrinsicInterior Q.model → Q.model.curves.length β ≤ δ → False := by
  dsimp only
  let Q := (Cuts.cut o X f ho).piece c
  intro β hs hi hl
  let γ := (A.primitiveEquiv g n X).symm (Q.primitiveProjection β)
  have hγ : A.primitiveEquiv g n X γ = Q.primitiveProjection β := Equiv.apply_symm_apply _ _
  apply not_short_simple_ambient_in_pruning_nonroot_of_two_edges A T AC Cuts ho RG hg hr hcuts
    hgen c hc hcover γ
  · rw [AC.simple_iff, hγ]
    exact interior_primitive_projection_simple Q β hs hi
  · rw [← A.length_eq, hγ, Q.length_preserved]
    exact hl
  · change pruningTrace A (internalPruningProjection A Q (fun _ : Fin 1 => β)) 0 ⊆ _
    rw [internalPruningProjection_trace]
    exact image_mono hi

end WP.V5.EndpointCuts
