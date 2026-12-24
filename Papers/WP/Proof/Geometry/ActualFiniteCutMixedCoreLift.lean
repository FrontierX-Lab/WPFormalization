import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore
import Papers.WP.Proof.Geometry.ActualRestrictedDirichletProjection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The same actual core, viewed in its original intrinsic orbit carrier. -/
def finiteCutCoreOrbitSet : Set (OrbitSurface (pieceGroup Δ F z)) :=
  Subtype.val '' finiteCutCompactCore Δ F z hz

/-- Only the nested subtype placement changes; no replacement core is selected. -/
def finiteCutCoreOrbitHomeomorph :
    finiteCutCompactCore Δ F z hz ≃ₜ finiteCutCoreOrbitSet Δ F z hz :=
  IsEmbedding.subtypeVal.homeomorphImage (finiteCutCompactCore Δ F z hz)

/-- The genuine original component group's Dirichlet lift of that very core. -/
def finiteCutMixedCoreLift : Set ℍ :=
  dirichletLift (pieceGroup Δ F z) z (finiteCutCoreOrbitSet Δ F z hz)

/-- Exact original domain and original ambient-cusp restriction, at every actual point. -/
theorem finiteCutMixedCoreLift_eq :
    finiteCutMixedCoreLift Δ F z hz = dirichletCell (pieceGroup Δ F z) z ∩
      (pieceDomain Δ F z ∩ OrbitSurface.projection Δ ⁻¹'
        deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz)) := by
  ext x
  constructor
  · rintro ⟨hxD, p, hpK, hpx⟩
    refine ⟨hxD, ?_, ?_⟩
    · apply (preimage_imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)
        (pieceDomain_invariant Δ F z)).subset
      change OrbitSurface.projection (pieceGroup Δ F z) x ∈ imageDomain _ _
      rw [← hpx]
      exact p.property
    · change ambientMap Δ F z p.val ∈
        deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz) at hpK
      change OrbitSurface.projection Δ x ∈
        deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz)
      rwa [hpx, ambientMap_project] at hpK
  · rintro ⟨hxD, hxC, hxK⟩
    refine ⟨hxD, ⟨OrbitSurface.projection (pieceGroup Δ F z) x, ⟨x, hxC, rfl⟩⟩, ?_, rfl⟩
    change ambientMap Δ F z (OrbitSurface.projection (pieceGroup Δ F z) x) ∈
      deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz)
    rwa [ambientMap_project]

/-- The actual restricted original quotient, followed by the same subtype homeomorphism. -/
def finiteCutMixedCoreProjection :
    C(finiteCutMixedCoreLift Δ F z hz, finiteCutCompactCore Δ F z hz) :=
  ⟨fun x => (finiteCutCoreOrbitHomeomorph Δ F z hz).symm
      (actualDirichletLiftProjection (pieceGroup Δ F z) z (finiteCutCoreOrbitSet Δ F z hz) x),
    (finiteCutCoreOrbitHomeomorph Δ F z hz).symm.continuous.comp
      (isQuotientMap_actualDirichletLiftProjection _ z _).continuous⟩

lemma finiteCutMixedCoreProjection_value (x : finiteCutMixedCoreLift Δ F z hz) :
    (finiteCutMixedCoreProjection Δ F z hz x).val.val =
      OrbitSurface.projection (pieceGroup Δ F z) x.val := by
  exact congrArg Subtype.val ((finiteCutCoreOrbitHomeomorph Δ F z hz).apply_symm_apply
    (actualDirichletLiftProjection (pieceGroup Δ F z) z (finiteCutCoreOrbitSet Δ F z hz) x))

/-- A genuine quotient onto the whole same core, not a desired attachment field. -/
theorem finiteCutMixedCoreProjection_quotient :
    IsQuotientMap (finiteCutMixedCoreProjection Δ F z hz) :=
  (finiteCutCoreOrbitHomeomorph Δ F z hz).symm.isQuotientMap.comp
    (isQuotientMap_actualDirichletLiftProjection _ z _)

/-- Its complete actual fiber relation, retaining all original group elements. -/
theorem finiteCutMixedCoreProjection_fiber (x y : finiteCutMixedCoreLift Δ F z hz) :
    finiteCutMixedCoreProjection Δ F z hz x = finiteCutMixedCoreProjection Δ F z hz y ↔
      ∃ γ : pieceGroup Δ F z, γ • x.val = y.val := by
  rw [← OrbitSurface.projection_eq_iff]
  constructor
  · intro h
    exact (finiteCutMixedCoreProjection_value Δ F z hz x).symm.trans
      ((congrArg (fun p : finiteCutCompactCore Δ F z hz => p.val.val) h).trans
        (finiteCutMixedCoreProjection_value Δ F z hz y))
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    rw [finiteCutMixedCoreProjection_value, finiteCutMixedCoreProjection_value]
    exact h

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hf hs hd

/-- Real compactness of the original lift, using the already-proved same actual core. -/
theorem finiteCutMixedCoreLift_compact : IsCompact (finiteCutMixedCoreLift Δ F z hz) :=
  isCompact_dirichletLift (pieceGroup Δ F z) z _
    ((finiteCutCompactCore_compact Δ F z hz hf hs hd).image continuous_subtype_val)

/-- A true strict outer radius exists; its artificial circle never belongs to the lifted core. -/
theorem finiteCutMixedCoreLift_bounded :
    ∃ R : ℝ, 0 < R ∧ finiteCutMixedCoreLift Δ F z hz ⊆ ball z R := by
  obtain ⟨R, hR, hball⟩ := (finiteCutMixedCoreLift_compact Δ F z hz hf hs hd).isBounded
    |>.subset_closedBall_lt 0 z
  refine ⟨R + 1, by linarith, ?_⟩
  intro x hx
  exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (hball hx)) (by linarith))

/-- Finite original local mover comparisons suffice on the entire bounded ball;
this is not the false assertion of a globally finite-sided whole subgroup quotient. -/
theorem finiteCutMixedCoreLift_finite_comparisons :
    ∃ R : ℝ, 0 < R ∧ finiteCutMixedCoreLift Δ F z hz ⊆ ball z R ∧
      ∀ x ∈ closedBall z R,
        (x ∈ finiteCutMixedCoreLift Δ F z hz ↔
          x ∈ pieceDomain Δ F z ∧
          OrbitSurface.projection Δ x ∈ deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz) ∧
          ∀ γ ∈ localMovers (pieceGroup Δ F z) z R, dist x z ≤ dist x (γ • z)) := by
  obtain ⟨R, hR, hball⟩ := finiteCutMixedCoreLift_bounded Δ F z hz hf hs hd
  refine ⟨R, hR, hball, ?_⟩
  intro x hx
  rw [finiteCutMixedCoreLift_eq]
  have hh : x ∈ dirichletCell (pieceGroup Δ F z) z ↔
      ∀ γ ∈ localMovers (pieceGroup Δ F z) z R, dist x z ≤ dist x (γ • z) := by
    simpa only [mem_localMovers, boundedMovers, mem_ofPred_eq] using
      mem_dirichletCell_iff_local (pieceGroup Δ F z) z x R hx
  exact ⟨fun h => ⟨h.2.1, h.2.2, hh.mp h.1⟩, fun h => ⟨hh.mpr h.2.2, h.1, h.2.1⟩⟩

end WP.Geometry.HyperbolicModel.FiniteCut
