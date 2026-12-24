import Papers.WP.Proof.Geometry.ActualCarrierCore.AxialContainment

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierHull
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint

theorem hull_closed (W : Set ℍ) : IsClosed (closedGeodesicHull W) := by
  apply isClosed_sInter
  intro C hC
  exact hC.1

theorem hull_convex (W : Set ℍ) : geodesicallyConvex (closedGeodesicHull W) := by
  intro a ha s t hs ht r hr
  rw [closedGeodesicHull, mem_sInter]
  intro C hC
  exact hC.2.1 a ha s t ((mem_sInter.mp hs) C hC) ((mem_sInter.mp ht) C hC) r hr

/-- An actual ambient isometry preserving the literal carrier also preserves
its defined closed geodesic hull. This is proved from hull minimality. -/
theorem hull_map_mem (W : Set ℍ) (f : ℍ → ℍ) (hf : Isometry f)
    (hW : ∀ x ∈ W, f x ∈ W) {x : ℍ} (hx : x ∈ closedGeodesicHull W) :
    f x ∈ closedGeodesicHull W := by
  apply CoreCover.hull_minimal W (f ⁻¹' closedGeodesicHull W)
    ((hull_closed W).preimage hf.continuous) ?_ ?_ hx
  · intro a ha s t hs ht r hr
    exact hull_convex W (f ∘ a) (hf.comp ha) s t hs ht r hr
  · intro y hy
    exact CoreCover.hull_contains W (hW y hy)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

/-- SAME true monodromy subgroup preserves the actual path carrier. -/
theorem liftedPathCarrier_invariant (g : carrierPSLGroup B hc l s z hz)
    (x : ℍ) (hx : x ∈ liftedPathCarrier B s z) :
    (g : PSL2) • x ∈ liftedPathCarrier B s z := by
  obtain ⟨a, ha, he⟩ := g.property
  have hbase := (CarrierMonodromy.mem_carrierDeckGroup_iff_joinedIn
    B.surface hc l (carrier B s) z hz a).mp ha
  have hax := CarrierMonodromy.joinedIn_smul B.surface hc l (carrier B s) a hx
  change JoinedIn (B.surface.project ⁻¹' carrier B s) z ((g : PSL2) • x)
  rw [← he, pslHom_action]
  exact hbase.trans hax

/-- The hull invariance uses the actual graph image, without a supporting
piece or RN realization supplied as a hypothesis. -/
theorem liftedPathHull_invariant (g : carrierPSLGroup B hc l s z hz)
    (x : ℍ) (hx : x ∈ closedGeodesicHull (liftedPathCarrier B s z)) :
    (g : PSL2) • x ∈ closedGeodesicHull (liftedPathCarrier B s z) :=
  hull_map_mem (liftedPathCarrier B s z) (fun y => (g : PSL2) • y)
    (isometry_smul ℍ (g : PSL2))
    (liftedPathCarrier_invariant B hc l s z hz g) hx

end WP.V5.Stage1.CarrierHull
