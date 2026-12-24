import Papers.WP.Proof.Geometry.DirichletTailBoundary
import Papers.WP.Proof.Geometry.CompactConvexFundamentalDomain

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicDirichlet

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.ConvexDomain

/-- The whole true closed horoball, at the original real depth rather than a fixed eighth. -/
def closedCuspLiftAtDepth (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (e : ℝ) : Set ℍ :=
  {x | dist x ((γ : SL(2, ℝ)) • x) ≤ 2 * e}

/-- The closed displacement locus really is the closure of the original signed open horoball. -/
lemma closedCuspLiftAtDepth_eq_closure (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (e : ℝ) (he : 0 < e) :
    closedCuspLiftAtDepth Γ γ e = closure (displacementRegion γ e) := by
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ hγ
  exact (closure_parabolic_displacementRegion P γ q hform hq e he).symm

/-- A true primitive horocycle level cannot lie in any original cusp's open e-thin part.
The strict quarter bound is used for both actual small-mover commutativity inequalities. -/
theorem projection_mem_core_of_parabolic_boundary_at_depth (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (e : ℝ) (hequarter : e < 1 / 4) (x : ℍ)
    (hx : dist x ((γ : SL(2, ℝ)) • x) = 2 * e) :
    OrbitSurface.projection Γ x ∈ deepParabolicTruncation Γ e := by
  intro hthin
  obtain ⟨β, hβ, hxβ⟩ := exists_primitive_small_mover_at_lift Γ e x hthin
  have hγsmall : dist x ((γ : SL(2, ℝ)) • x) < 1 / 2 := by linarith
  have hβsmall : dist x ((β : SL(2, ℝ)) • x) < 1 / 2 := by
    change dist x ((β : SL(2, ℝ)) • x) < 2 * e at hxβ
    linarith
  have hc := deck_commute_of_small_displacement Γ γ β x hγsmall hβsmall
  rcases primitive_parabolic_eq_or_inv_of_commute Γ γ β hγ.1 hγ.2.1 hγ.2.2
    hβ.1 hβ.2.2 hc with hh | hh
  · change dist x ((β : SL(2, ℝ)) • x) < 2 * e at hxβ
    rw [hh] at hxβ
    linarith
  · rw [hh] at hxβ
    have hhx : x ∈ displacementRegion γ e := by
      simpa only [Subgroup.coe_inv, displacementRegion_inv] using hxβ
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * e at hhx
    linarith

/-- A closed horoball meeting the TRUE relative convex Dirichlet domain crosses its
own actual horocycle in that same domain and in the exact original depth-e core. -/
theorem closed_cusp_meets_relative_core_of_meets_domain (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (hoC : o ∈ C) (e : ℝ) (hequarter : e < 1 / 4)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ e)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (x : ℍ)
    (hxD : x ∈ dirichletCell Γ o) (hxC : x ∈ C)
    (hxH : x ∈ closedCuspLiftAtDepth Γ γ e) :
    ∃ w : ℍ, w ∈ fundamentalDomain Γ C o ∧
      OrbitSurface.projection Γ w ∈ deepParabolicTruncation Γ e ∧
      dist w ((γ : SL(2, ℝ)) • w) = 2 * e := by
  have hstart : 2 * e ≤ dist o ((γ : SL(2, ℝ)) • o) := by
    apply le_of_not_gt
    intro hh
    exact ho ⟨o, rfl, γ, hγ.1, hγ.2.1, hh⟩
  obtain ⟨σ, a, b, hσ, ha, hb, hσD⟩ := exists_isometric_interval_dirichletCell Γ o o x
    (center_mem_dirichletCell Γ o) hxD
  let : PreconnectedSpace (uIcc a b) := Subtype.preconnectedSpace isPreconnected_uIcc
  let t₀ : uIcc a b := ⟨a, left_mem_uIcc⟩
  let t₁ : uIcc a b := ⟨b, right_mem_uIcc⟩
  let f : uIcc a b → ℝ := fun t => dist (σ t.val) ((γ : SL(2, ℝ)) • σ t.val)
  have hc : Continuous (fun t : uIcc a b => σ t.val) :=
    hσ.continuous.comp continuous_subtype_val
  have hf : Continuous f := hc.dist ((isometry_smul ℍ (γ : SL(2, ℝ))).continuous.comp hc)
  have h₀ : 2 * e ≤ f t₀ := by simpa only [f, t₀, ha] using hstart
  have h₁ : f t₁ ≤ 2 * e := by
    simpa only [f, t₁, hb, closedCuspLiftAtDepth, mem_ofPred_eq] using hxH
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₀ hf ⟨h₁, h₀⟩
  have hwD : σ t.val ∈ dirichletCell Γ o := hσD ⟨t.val, t.property, rfl⟩
  have hwC : σ t.val ∈ C := hconv σ hσ a b (ha.symm ▸ hoC) (hb.symm ▸ hxC)
    t.val t.property
  exact ⟨σ t.val, ⟨hwD, hwC⟩,
    projection_mem_core_of_parabolic_boundary_at_depth Γ γ hγ e hequarter (σ t.val) ht, ht⟩

end WP.Geometry.HyperbolicDirichlet
