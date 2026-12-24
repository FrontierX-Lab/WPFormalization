import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedFreeLocus
import Papers.WP.Proof.Geometry.NativeCoherentLift.ClippedDiskRayRetraction

/-! The literal truncated Dirichlet disk has a continuous far-ray retraction
that fixes every point belonging to a nontrivial original projection fiber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)

/-- The actual radius disk retracts toward its far boundary through a
projection-invariant deformation, fixing all original side contacts. -/
theorem exists_nativeTruncated_collapse_with_interval {r : ℝ} (hr : 0 < r)
    (hP : nativeRadiusPatch Γ hTF r ≠ univ) :
    let K := nativeTruncatedDirichlet Γ r
    ∃ R : C(K, K), (∀ x : K, R (R x) = R x) ∧
      (∀ x y : K, x ≠ y → projection (nativeSurfaceGroup Γ hTF) x.val =
        projection (nativeSurfaceGroup Γ hTF) y.val → R x = x) ∧
      (∀ x : K, (R x).val ∈ sphere UpperHalfPlane.I r ∨
        ∃ a : Γ, a ≠ 1 ∧ dist (R x).val UpperHalfPlane.I = dist (R x).val (a • UpperHalfPlane.I)) ∧
      (∀ (x : K) (a : Γ), a ≠ 1 → dist x.val UpperHalfPlane.I = dist x.val (a • UpperHalfPlane.I) → R x = x) ∧
      ∃ l u : ℝ, Nonempty (range R ≃ₜ Icc l u) := by
  classical
  let z := UpperHalfPlane.I
  let K := nativeTruncatedDirichlet Γ r
  let ρ := nativeKleinRadius r
  obtain ⟨F, hF, hBeyond⟩ := exists_nativeTruncatedDirichlet_comparisons Γ hTF r
  let J := {a : F // a.val ≠ 1}
  let f (a : J) := kleinComparisonAffine z (a.val.val • z)
  let D := closedBall (0 : ℂ) ρ ∩ affineRegion f
  have hImage : klein '' K = D := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(nativeKlein_mem_closedBall hr.le x).mpr hx.1, fun a =>
        (dist_le_iff_klein_halfplane z (a.val.val • z) x).mp (hx.2 a.val.val)⟩
    · intro hw
      have hw' : w ∈ ball (0 : ℂ) 1 := (closedBall_subset_ball (nativeKleinRadius_pos_lt_one hr).2) hw.1
      let x := kleinHomeomorph.symm ⟨w, hw'⟩
      have hx : klein x = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw'⟩)
      refine ⟨x, ?_, hx⟩
      change x ∈ nativeTruncatedDirichlet Γ r
      rw [hF]
      refine ⟨(nativeKlein_mem_closedBall hr.le x).mp (hx.symm ▸ hw.1), ?_⟩
      intro a ha
      by_cases h1 : a = 1
      · simp [h1]
      · exact (dist_le_iff_klein_halfplane z (a • z) x).mpr
          (show f (⟨⟨a, ha⟩, h1⟩ : J) (klein x) ≤ 0 from hx.symm ▸ hw.2 ⟨⟨a, ha⟩, h1⟩)
  have hκ : IsOpenEmbedding klein := by
    change IsOpenEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenEmbedding_subtypeVal.comp kleinHomeomorph.isOpenEmbedding
  let A := klein '' nativeDirichletFreeLocus Γ
  have hA : IsOpen A := hκ.isOpenMap _ (isOpen_nativeDirichletFreeLocus Γ hTF)
  obtain ⟨x₀, hx₀, hxStrict⟩ := exists_nativeDirichletFreeLocus_radius_contact Γ hTF hr hP
  have hContact : klein x₀ ∈ sphere (0 : ℂ) ρ := (nativeKlein_mem_sphere hr.le x₀).mpr hx₀
  have hOutside : ∃ p ∈ A, p ∉ closedBall (0 : ℂ) ρ := by
    by_contra! h
    have hInt := interior_maximal (show A ⊆ closedBall (0 : ℂ) ρ from h) hA
      (mem_image_of_mem klein hxStrict)
    rw [interior_closedBall'] at hInt
    exact (ne_of_lt (mem_ball.mp hInt)) (mem_sphere.mp hContact)
  obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := hOutside
  have hStrict (a : J) : f a (klein v) < 0 := by
    have h := hv a.val.val a.property
    have hle := (dist_le_iff_klein_halfplane z (a.val.val • z) v).mp h.le
    refine lt_of_le_of_ne hle ?_
    exact fun hZero => h.ne ((dist_eq_iff_kleinDistanceForm_zero z (a.val.val • z) v).mpr hZero)
  have hD : D.Nonempty := by
    rw [← hImage]
    refine ⟨klein z, z, ?_, rfl⟩
    refine ⟨mem_closedBall_self hr.le, fun a => ?_⟩
    show dist z z ≤ dist z (a • z)
    rw [dist_self]
    exact dist_nonneg
  obtain ⟨R, hRid, hRfix, hRend, l, u, E, _⟩ := exists_clippedDisk_ray_retraction_with_interval f
    (nativeKleinRadius_pos_lt_one hr).1.le (klein v) hp hStrict hD
  let e := (hκ.toIsEmbedding.homeomorphImage K).trans (Homeomorph.setCongr hImage)
  have he (x : K) : (e x).val = klein x.val := rfl
  let Q : C(K, K) := ⟨fun x => e.symm (R (e x)), e.symm.continuous.comp (R.continuous.comp e.continuous)⟩
  have hQ (x : K) : e (Q x) = R (e x) := e.apply_symm_apply _
  have hQFix (x : K) (a : Γ) (ha1 : a ≠ 1) (ha : dist x.val z = dist x.val (a • z)) : Q x = x := by
    have haF : a ∈ F := by
      by_contra haNot
      exact (hBeyond x.val x.property.1 a haNot).ne ha
    apply e.injective
    rw [hQ]
    apply hRfix
    refine ⟨⟨⟨a, haF⟩, ha1⟩, ?_⟩
    rw [he]
    exact (dist_eq_iff_kleinDistanceForm_zero z (a • z) x.val).mp ha
  refine ⟨Q, ?_, ?_, ?_, hQFix, ?_⟩
  · intro x
    apply e.injective
    calc
      e (Q (Q x)) = R (e (Q x)) := hQ (Q x)
      _ = R (R (e x)) := congrArg R (hQ x)
      _ = R (e x) := hRid (e x)
      _ = e (Q x) := (hQ x).symm
  · intro x y hn heq
    let x' : nativeClosedDirichlet Γ := ⟨x.val, x.property.2⟩
    let y' : nativeClosedDirichlet Γ := ⟨y.val, y.property.2⟩
    obtain ⟨a, ha, hY⟩ := (native_closed_dirichlet_fibre_contact Γ hTF x' y').mp heq
    have ha1 : a ≠ 1 := by
      intro hzA
      exact hn (Subtype.ext (by simpa only [hzA, inv_one, one_smul] using hY.symm))
    exact hQFix x a ha1 ha
  · intro x
    rcases hRend (e x) with hS | ⟨a, ha⟩
    · left
      apply (nativeKlein_mem_sphere hr.le (Q x).val).mp
      rw [← he, hQ]
      exact hS
    · right
      refine ⟨a.val.val, a.property, ?_⟩
      apply (dist_eq_iff_kleinDistanceForm_zero z (a.val.val • z) (Q x).val).mpr
      rw [← he, hQ]
      exact ha

  · have hImageR : e '' range Q = range R := by
      apply Set.Subset.antisymm
      · rintro y ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨e x, (hQ x).symm⟩
      · rintro y ⟨x, rfl⟩
        refine ⟨Q (e.symm x), mem_range_self (e.symm x), ?_⟩
        rw [hQ, e.apply_symm_apply]
    exact ⟨l, u, ⟨((e.isEmbedding.homeomorphImage (range Q)).trans (Homeomorph.setCongr hImageR)).trans E⟩⟩

#print axioms exists_nativeTruncated_collapse_with_interval

/-- The actual radius disk retracts toward its far boundary through a
projection-invariant deformation, fixing all original side contacts. -/
theorem exists_nativeTruncated_collapse_fixing_fibres {r : ℝ} (hr : 0 < r)
    (hP : nativeRadiusPatch Γ hTF r ≠ univ) :
    let K := nativeTruncatedDirichlet Γ r
    ∃ R : C(K, K), (∀ x : K, R (R x) = R x) ∧
      (∀ x y : K, x ≠ y → projection (nativeSurfaceGroup Γ hTF) x.val =
        projection (nativeSurfaceGroup Γ hTF) y.val → R x = x) ∧
      (∀ x : K, (R x).val ∈ sphere UpperHalfPlane.I r ∨
        ∃ a : Γ, a ≠ 1 ∧ dist (R x).val UpperHalfPlane.I = dist (R x).val (a • UpperHalfPlane.I)) := by
  obtain ⟨R,hId,hFix,hEnd,_,_⟩ := exists_nativeTruncated_collapse_with_interval Γ hTF hr hP
  exact ⟨R,hId,hFix,hEnd⟩

end WP.V5.Stage1.CoherentLift
