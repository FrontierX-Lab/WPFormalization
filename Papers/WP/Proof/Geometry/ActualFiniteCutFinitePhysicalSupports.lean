import Papers.WP.Proof.Geometry.ActualFiniteCutFiniteActiveDecks

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- A true physical frontier point in the relative domain is never e-thin: every
piece parabolic's deeper entire horoball lies in U, which is disjoint from this frontier. -/
theorem relative_physical_frontier_in_core (x : ℍ)
    (hx : x ∈ relativeFiniteCutDomain Δ F z hz hf)
    (hxF : x ∈ frontier (pieceDomain Δ F z)) :
    x ∈ relativeFiniteCutCoreLift Δ F z hz hf := by
  rw [relativeFiniteCutCoreLift_eq]
  refine ⟨hx, ?_⟩
  intro hthin
  obtain ⟨γ, hγ, hxγ⟩ := exists_primitive_small_mover_at_lift (pieceGroup Δ F z) _ x hthin
  have hle := finiteCutCoreDepth_le_tail Δ F z hz
  have hpos := finiteCutCuspDepth_pos Δ F z hz
  have hxdeep : x ∈ displacementRegion γ (finiteCutCuspDepth Δ F z hz) := by
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * finiteCutCuspDepth Δ F z hz
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * finiteCutCoreDepth Δ F z hz at hxγ
    linarith
  have hxU := (finiteCutCuspRegion_inside Δ F z hz γ hγ.1 hγ.2.1).2 hxdeep
  exact hxF.2 (component_subset_interior_domain Δ F z hxU)

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- Distinct ACTUAL complete original cut-line sets meeting the real compact core lift. -/
def relativePhysicalSupportLines : Finset (Set ℍ) :=
  (finite_lifts_meeting_compact Δ F (relativeFiniteCutCoreLift Δ F z hz hf)
    (relativeFiniteCutCoreLift_compact Δ F z hz hf hs hd)).toFinset

lemma mem_relativePhysicalSupportLines (L : Set ℍ) :
    L ∈ relativePhysicalSupportLines Δ F z hz hf hs hd ↔ L ∈ liftLines Δ F ∧
      (L ∩ relativeFiniteCutCoreLift Δ F z hz hf).Nonempty := Set.Finite.mem_toFinset _

/-- Every actual physical contribution to the WHOLE relative frontier uses one of these lines. -/
theorem relative_physical_frontier_finite_lines (x : ℍ)
    (hx : x ∈ relativeFiniteCutDomain Δ F z hz hf)
    (hxF : x ∈ frontier (pieceDomain Δ F z)) :
    ∃ L ∈ relativePhysicalSupportLines Δ F z hz hf hs hd, x ∈ L := by
  have hxcut := pieceDomain_frontier_subset_cut Δ F z hz hxF
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hxcut)
  obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
  exact ⟨L, (mem_relativePhysicalSupportLines Δ F z hz hf hs hd L).mpr
    ⟨hLF, x, hxL, relative_physical_frontier_in_core Δ F z hz hf x hx hxF⟩, hxL⟩

/-- The original selected cut representatives give genuine full continuous affine supports,
with original whole-line zero loci and strictness at the actual new center in the same U. -/
theorem exists_relative_physical_support_affines :
    ∃ ℓ : relativePhysicalSupportLines Δ F z hz hf hs hd → ℂ →ᴬ[ℝ] ℝ,
      (∀ i, ∃ c ∈ F, ∃ δ : Δ, i.val = axisLift Δ c δ ∧
        ℓ i = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
      (∀ i, ∀ x ∈ pieceDomain Δ F z, ℓ i (klein x) ≤ 0) ∧
      (∀ i, ℓ i (klein (finiteCutInteriorCoreCenter Δ F z hz hf)) < 0) ∧
      ∀ i x, ℓ i (klein x) = 0 ↔ x ∈ i.val := by
  classical
  let T := relativePhysicalSupportLines Δ F z hz hf hs hd
  have hline (i : T) := ((mem_relativePhysicalSupportLines Δ F z hz hf hs hd i.val).mp i.property).1
  choose c hc δ hδ using hline
  let ℓ : T → ℂ →ᴬ[ℝ] ℝ := fun i =>
    centerOrientedAffine (boundaryAxisAffine (liftFrame Δ (c i) (δ i))) (klein z)
  refine ⟨ℓ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨c i, hc i, δ i, hδ i, rfl⟩
  · intro i x hx
    exact pieceDomain_oriented_nonpos Δ F z hz (c i) (hc i) (δ i) x hx
  · intro i
    exact component_oriented_strict Δ F z hz (c i) (hc i) (δ i)
      (finiteCutInteriorCoreCenter Δ F z hz hf)
      (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)
  · intro i x
    change centerOrientedAffine (boundaryAxisAffine (liftFrame Δ (c i) (δ i)))
      (klein z) (klein x) = 0 ↔ _
    rw [centerOrientedAffine_zero, boundaryAxisAffine_zero_iff,
      ← axisLift_eq_normalized, ← hδ i]

end WP.Geometry.HyperbolicModel.FiniteCut
