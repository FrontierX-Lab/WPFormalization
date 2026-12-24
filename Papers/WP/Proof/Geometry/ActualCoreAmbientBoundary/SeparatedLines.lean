import Papers.WP.Proof.Geometry.ActualCorePrimitivity.ConvexOverlap
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Halfplane
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open ConvexDomain WP.Geometry.HyperbolicGaussBonnet

/-- The nonpositive-side version of the actual full-geodesic contact
rigidity, obtained through the genuine quarter-turn action. -/
theorem axis_zero_of_nonpos (M : SL(2, ℝ))
    (hside : ∀ t : ℝ, (M • axis t).re ≤ 0)
    (s : ℝ) (hs : (M • axis s).re = 0) : ∀ t : ℝ, (M • axis t).re = 0 := by
  let R := Classification.quarterTurn⁻¹
  have ha : R 0 0 = 0 := by rw [Classification.quarterTurn_inv_val]; rfl
  have hd : R 1 1 = 0 := by rw [Classification.quarterTurn_inv_val]; rfl
  have hR (x : ℍ) := antidiagonal_re R ha hd x
  have hsideR (t : ℝ) : 0 ≤ ((R * M) • axis t).re := by
    rw [mul_smul, (hR _).1]
    exact div_nonneg (neg_nonneg.mpr (hside t)) (hR _).2.le
  have hsR : ((R * M) • axis s).re = 0 := by
    rw [mul_smul, (hR _).1, hs, neg_zero, zero_div]
  have hz := CoreBoundary.axis_zero_of_one_sided (R * M) hsideR s hsR
  intro t
  have he := hz t
  rw [mul_smul, (hR _).1] at he
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (hR _).2.ne')

/-- A complete line in one convex domain touching the imaginary axis in
another cannot cross that axis when the genuine interiors are disjoint.
The separating functional and its actual coordinate form are proved. -/
theorem line_zero_of_disjoint_interiors (S T : Set ℍ)
    (hS : GeodesicallyConvex S) (hT : GeodesicallyConvex T)
    (hSI : (interior S).Nonempty) (hTI : (interior T).Nonempty)
    (hdis : Disjoint (interior S) (interior T))
    (haxis : range axis ⊆ S) (M : SL(2, ℝ))
    (hline : range (conjugateAxis M) ⊆ T)
    (s : ℝ) (hs : conjugateAxis M s = axis 0) :
    ∀ t : ℝ, (M • axis t).re = 0 := by
  have hKdis : Disjoint (interior (klein '' S)) (interior (klein '' T)) := by
    apply Set.disjoint_left.mpr
    intro w hwS hwT
    obtain ⟨x, _, hxw⟩ := interior_subset hwS
    have hxS : x ∈ interior S := by
      rw [← preimage_interior_klein_image]
      change klein x ∈ interior (klein '' S)
      exact hxw ▸ hwS
    have hxT : x ∈ interior T := by
      rw [← preimage_interior_klein_image]
      change klein x ∈ interior (klein '' T)
      exact hxw ▸ hwT
    exact Set.disjoint_left.mp hdis hxS hxT
  obtain ⟨f, u, hfS, hfT⟩ := geometric_hahn_banach_open_open
    (convex_klein_image S hS).interior isOpen_interior
    (convex_klein_image T hT).interior isOpen_interior hKdis
  have hKSI : (interior (klein '' S)).Nonempty := by
    obtain ⟨x, hx⟩ := hSI
    refine ⟨klein x, ?_⟩
    change x ∈ klein ⁻¹' interior (klein '' S)
    rwa [preimage_interior_klein_image]
  have hKTI : (interior (klein '' T)).Nonempty := by
    obtain ⟨x, hx⟩ := hTI
    refine ⟨klein x, ?_⟩
    change x ∈ klein ⁻¹' interior (klein '' T)
    rwa [preimage_interior_klein_image]
  have hclS : klein '' S ⊆ closure (interior (klein '' S)) := by
    rw [(convex_klein_image S hS).closure_interior_eq_closure_of_nonempty_interior hKSI]
    exact subset_closure
  have hclT : klein '' T ⊆ closure (interior (klein '' T)) := by
    rw [(convex_klein_image T hT).closure_interior_eq_closure_of_nonempty_interior hKTI]
    exact subset_closure
  have hweakS (x : ℂ) (hx : x ∈ klein '' S) : f x ≤ u :=
    closure_minimal (fun y hy => (hfS y hy).le) (isClosed_le f.continuous continuous_const) (hclS hx)
  have hweakT (x : ℂ) (hx : x ∈ klein '' T) : u ≤ f x :=
    closure_minimal (fun y hy => (hfT y hy).le) (isClosed_le continuous_const f.continuous) (hclT hx)
  have h0 : klein (axis 0) = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom, axis]
  have h0S : 0 ∈ klein '' S := ⟨axis 0, haxis (mem_range_self 0), h0⟩
  have h0T : 0 ∈ klein '' T :=
    ⟨axis 0, hs ▸ hline (mem_range_self s), h0⟩
  have hu : u = 0 := by
    have h1 := hweakS 0 h0S
    have h2 := hweakT 0 h0T
    simp only [map_zero] at h1 h2
    exact le_antisymm h2 h1
  have hp : (3 / 5 : ℝ) • Complex.I ∈ klein '' S := by
    refine ⟨axis (Real.log 2), haxis (mem_range_self _), ?_⟩
    apply Complex.ext <;>
      norm_num [klein, kleinDenom, axis, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hm : (-3 / 5 : ℝ) • Complex.I ∈ klein '' S := by
    refine ⟨axis (Real.log (1 / 2)), haxis (mem_range_self _), ?_⟩
    apply Complex.ext <;>
      norm_num [klein, kleinDenom, axis, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfI : f Complex.I = 0 := by
    have hp' := hweakS _ hp
    have hm' := hweakS _ hm
    rw [map_smul, smul_eq_mul, hu] at hp' hm'
    linarith
  have hf (z : ℂ) : f z = z.re * f 1 := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg f hz
      _ = _ := by simp only [map_add, map_smul, hfI, smul_eq_mul, mul_zero, add_zero]
  have hf1 : f 1 ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := hKSI
    have h := hfS x hx
    rw [hf x, he, mul_zero, hu] at h
    exact lt_irrefl 0 h
  have hsign (t : ℝ) : 0 ≤ (klein (M • axis t)).re * f 1 := by
    have h := hweakT _ ⟨conjugateAxis M t, hline (mem_range_self t), rfl⟩
    rw [hu, hf] at h
    exact h
  have hs0 : (M • axis s).re = 0 := by
    change (conjugateAxis M s).re = 0
    rw [hs, axis_re]
  rcases lt_or_gt_of_ne hf1 with hn | hp
  · apply axis_zero_of_nonpos M ?_ s hs0
    intro t
    have hK : (klein (M • axis t)).re ≤ 0 :=
      nonpos_of_mul_nonneg_left (hsign t) hn
    change 2 * (M • axis t).re / kleinDenom (M • axis t) ≤ 0 at hK
    have hnumer := mul_nonpos_of_nonpos_of_nonneg hK (kleinDenom_pos (M • axis t)).le
    rw [div_mul_cancel₀ _ (kleinDenom_pos (M • axis t)).ne'] at hnumer
    linarith
  · apply CoreBoundary.axis_zero_of_one_sided M ?_ s hs0
    intro t
    have hK : 0 ≤ (klein (M • axis t)).re :=
      nonneg_of_mul_nonneg_left (hsign t) hp
    change 0 ≤ 2 * (M • axis t).re / kleinDenom (M • axis t) at hK
    have hnumer := mul_nonneg hK (kleinDenom_pos (M • axis t)).le
    rw [div_mul_cancel₀ _ (kleinDenom_pos (M • axis t)).ne'] at hnumer
    linarith

end WP.V5.Stage1.CoreAmbientBoundary
