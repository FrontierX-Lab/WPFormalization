import Papers.WP.Proof.Critical.ActualTupleCut.NativeNoncrossing
import Papers.WP.Proof.Local.BoundaryWords.Hull

/-! A foreign complete geodesic avoiding a genuine convex interior can only
meet one of its complete boundary lines by coinciding. Open/closed domain
conditions are not replaced by a topological desired-cut field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.ActualTupleCut
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.CoreAmbientBoundary

theorem line_zero_of_avoids_interior (S : Set ℍ)
    (hS : GeodesicallyConvex S) (hSI : (interior S).Nonempty)
    (haxis : range axis ⊆ S) (M : SL(2,ℝ))
    (hdis : Disjoint (interior S) (range (conjugateAxis M)))
    (s : ℝ) (hs : conjugateAxis M s=axis 0) :
    ∀t : ℝ,(M • axis t).re=0 := by
  have hKdis : Disjoint (interior (klein '' S)) (klein '' range (conjugateAxis M)) := by
    apply Set.disjoint_left.mpr
    rintro q hqS ⟨x,hx,hxq⟩
    have hxS : x∈interior S := by
      rw [←preimage_interior_klein_image]
      change klein x∈interior (klein '' S)
      rw [hxq]
      exact hqS
    exact Set.disjoint_left.mp hdis hxS hx
  obtain ⟨f,u,hfS,hfT⟩:=geometric_hahn_banach_open
    (convex_klein_image S hS).interior isOpen_interior
    (convex_klein_image (range (conjugateAxis M))
      (WP.V5.Local.BoundaryWords.normalizedLine_geodesicallyConvex M)) hKdis
  have hKSI : (interior (klein '' S)).Nonempty := by
    obtain ⟨x, hx⟩ := hSI
    refine ⟨klein x, ?_⟩
    change x ∈ klein ⁻¹' interior (klein '' S)
    rwa [preimage_interior_klein_image]
  have hclS : klein '' S ⊆ closure (interior (klein '' S)) := by
    rw [(convex_klein_image S hS).closure_interior_eq_closure_of_nonempty_interior hKSI]
    exact subset_closure
  have hweakS (x : ℂ) (hx : x ∈ klein '' S) : f x ≤ u :=
    closure_minimal (fun y hy => (hfS y hy).le) (isClosed_le f.continuous continuous_const) (hclS hx)
  have hweakT (x : ℂ) (hx : x∈klein '' range (conjugateAxis M)) : u≤f x:=hfT x hx
  have h0 : klein (axis 0) = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom, axis]
  have h0S : 0 ∈ klein '' S := ⟨axis 0, haxis (mem_range_self 0), h0⟩
  have h0T : 0 ∈ klein '' range (conjugateAxis M) :=
    ⟨axis 0, hs ▸ mem_range_self s, h0⟩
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
    have h := hweakT _ ⟨conjugateAxis M t, mem_range_self t, rfl⟩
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

/-- No auxiliary second surface/domain is required: one foreign complete
geodesic avoiding the genuine interior cannot cross a whole contained line. -/
theorem lines_eq_of_contact_avoids_interior (C : Set ℍ)
    (hC : GeodesicallyConvex C) (hCI : (interior C).Nonempty)
    (P Q : SL(2,ℝ)) (hP : range (conjugateAxis P)⊆C)
    (hdis : Disjoint (interior C) (range (conjugateAxis Q)))
    (s t : ℝ) (hcontact : conjugateAxis Q t=conjugateAxis P s) :
    range (conjugateAxis P)=range (conjugateAxis Q) := by
  let R:=P*diagonal s
  let S:Set ℍ:=(fun x : ℍ=>R • x) ⁻¹' C
  let M:=R⁻¹*Q
  have hS : GeodesicallyConvex S:=geodesicallyConvex_smul_preimage C hC R
  have hpre : interior S=(fun x : ℍ=>R • x) ⁻¹' interior C:=
    BoundaryPrimitive.smul_preimage_interior R C
  have hSI : (interior S).Nonempty := by
    obtain ⟨x,hx⟩:=hCI
    refine ⟨R⁻¹ • x,?_⟩
    rw [hpre]
    simpa only [Set.mem_preimage,smul_inv_smul] using hx
  have haxis : range axis⊆S := by
    rintro x ⟨u,rfl⟩
    change R • axis u∈C
    simpa only [R,mul_smul,diagonal_axis,conjugateAxis] using hP (mem_range_self (u+s))
  have hd : Disjoint (interior S) (range (conjugateAxis M)) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨u,rfl⟩
    rw [hpre] at hx
    have hxC : conjugateAxis Q u∈interior C := by
      simpa only [M,conjugateAxis,mul_smul,smul_inv_smul,Set.mem_preimage] using hx
    exact Set.disjoint_left.mp hdis hxC (mem_range_self u)
  have hMcontact : conjugateAxis M t=axis 0 := by
    apply (isometry_smul ℍ R).injective
    change R • ((R⁻¹*Q) • axis t)=R • axis 0
    simp only [mul_smul,smul_inv_smul]
    change conjugateAxis Q t=R • axis 0
    rw [hcontact]
    simp only [R,mul_smul,diagonal_axis,zero_add,conjugateAxis]
  have hz:=line_zero_of_avoids_interior S hS hSI haxis M hd t hMcontact
  have hQR : range (conjugateAxis Q)⊆range (conjugateAxis R) := by
    rintro x ⟨u,rfl⟩
    apply (frame_axis_iff R _).mpr
    simpa only [M,conjugateAxis,mul_smul] using hz u
  have hRrange : range (conjugateAxis R)=range (conjugateAxis P) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u+s,by simp only [R,conjugateAxis,mul_smul,diagonal_axis]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u-s,by simp only [R,conjugateAxis,mul_smul,diagonal_axis,sub_add_cancel]⟩
  exact hRrange.symm.trans (geodesicLine_eq_of_subset Q R hQR).symm

end WP.V5.Stage1.ActualTupleCut
