import Papers.WP.Proof.Geometry.ActualFiniteCutSideClassification
import Papers.WP.Proof.Geometry.KleinClosedDiskAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

/-- The original actual distance equality cut out in the SAME whole affine region. -/
def closedRelativeDeckContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
    {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ) (γ : Γ) : Set ℂ :=
  {w ∈ affineRegion f | kleinDistanceForm o (γ • o) w = 0}

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)

lemma klein_image_restrictedContact_eq_disk_cut
    (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f) (γ : Γ) :
    klein '' restrictedContact Γ C o γ = ball (0 : ℂ) 1 ∩ closedRelativeDeckContact Γ o f γ := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, (hpoint x).mp ⟨hx.2.1, hx.1⟩,
      (dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp hx.2.2⟩
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  · rintro ⟨hwB, hwP, hwzero⟩
    obtain ⟨x, hx⟩ := kleinHomeomorph.surjective ⟨w, hwB⟩
    have hk : klein x = w := congrArg Subtype.val hx
    have hxD := (hpoint x).mpr (hk.symm ▸ hwP)
    refine ⟨x, ⟨hxD.2, hxD.1, ?_⟩, hk⟩
    apply (dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mpr
    rwa [hk]

lemma kleinAction_image_metric_restrictedContact (hInv : Invariant Γ C) (γ : Γ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) ''
      (klein '' restrictedContact Γ C o γ) = klein '' restrictedContact Γ C o γ⁻¹ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))
  calc
    kleinAction g '' (klein '' restrictedContact Γ C o γ) =
        (fun x => kleinAction g (klein x)) '' restrictedContact Γ C o γ := by rw [image_image]
    _ = klein '' (γ⁻¹ • restrictedContact Γ C o γ) := by
      change _ = klein '' ((fun x : ℍ => γ⁻¹ • x) '' restrictedContact Γ C o γ)
      rw [image_image]
      congr 1
      funext x
      exact kleinAction_klein g x
    _ = klein '' restrictedContact Γ C o γ⁻¹ := by
      rw [inv_smul_restrictedContact Γ C o hInv]

variable [Finite ι]

lemma isClosed_closedRelativeDeckContact (γ : Γ) :
    IsClosed (closedRelativeDeckContact Γ o f γ) := by
  apply (isClosed_affineRegion f).inter
  exact isClosed_eq (kleinComparisonAffine o (γ • o)).continuous continuous_const

omit [Finite ι] in
lemma convex_closedRelativeDeckContact (γ : Γ) :
    Convex ℝ (closedRelativeDeckContact Γ o f γ) := by
  apply (convex_affineRegion f).inter
  exact Convex.affine_preimage (kleinComparisonAffine o (γ • o)).toAffineMap (convex_singleton 0)

/-- Taking the true closure adds all genuine ideal endpoints of a nonempty original
metric contact, with no whole-group area or artificial compactification premise. -/
theorem closure_klein_restrictedContact
    (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
    (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1) (γ : Γ)
    (hn : (restrictedContact Γ C o γ).Nonempty) :
    closure (klein '' restrictedContact Γ C o γ) = closedRelativeDeckContact Γ o f γ := by
  obtain ⟨x, hx⟩ := hn
  rw [klein_image_restrictedContact_eq_disk_cut Γ C o f hpoint]
  apply closure_convex_disk_cut _ (isClosed_closedRelativeDeckContact Γ o f γ)
    (convex_closedRelativeDeckContact Γ o f γ) (fun _ hw => hsub hw.1) (klein x)
  · exact ⟨(hpoint x).mp ⟨hx.2.1, hx.1⟩,
      (dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp hx.2.2⟩
  · simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x

/-- The ACTUAL inverse Klein group action maps this WHOLE closed original contact onto
its opposite original contact, including ideal endpoints, by real contact and closure transport. -/
theorem kleinAction_image_closedRelativeDeckContact (hInv : Invariant Γ C)
    (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
    (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1) (γ : Γ)
    (hn : (restrictedContact Γ C o γ).Nonempty) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) ''
      closedRelativeDeckContact Γ o f γ = closedRelativeDeckContact Γ o f γ⁻¹ := by
  have hnInv : (restrictedContact Γ C o γ⁻¹).Nonempty := by
    obtain ⟨x, hx⟩ := hn
    refine ⟨γ⁻¹ • x, ?_⟩
    rw [← inv_smul_restrictedContact Γ C o hInv γ]
    exact ⟨x, hx, rfl⟩
  rw [← closure_klein_restrictedContact Γ C o f hpoint hsub γ hn]
  rw [kleinAction_image_closure]
  · rw [kleinAction_image_metric_restrictedContact Γ C o hInv,
      closure_klein_restrictedContact Γ C o f hpoint hsub γ⁻¹ hnInv]
  · rintro w ⟨x, _hx, rfl⟩
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x

end WP.Geometry.HyperbolicModel.ConvexDomain
