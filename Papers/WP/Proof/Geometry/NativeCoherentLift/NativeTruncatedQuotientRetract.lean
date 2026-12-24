import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedDirichlet
import Hatcher.Topology.StrongDeformationRetract
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedCollapse

/-! The deformation of the true truncated cell descends through the original
orbit projection and is relative to the image of the retracted boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)

/-- The chosen collapse of the actual truncated cell induces a strong
retraction exactly onto the projection of its range. -/
theorem nativeRadiusPatch_strongDeformationRetract_range {r : ℝ} (hr : 0 < r)
    (R : C(nativeTruncatedDirichlet Γ r, nativeTruncatedDirichlet Γ r))
    (hRid : ∀ x, R (R x) = R x)
    (hRFibre : ∀ x y : nativeTruncatedDirichlet Γ r, x ≠ y →
      projection (nativeSurfaceGroup Γ hTF) x.val = projection (nativeSurfaceGroup Γ hTF) y.val → R x = x) :
    let Y := nativeRadiusPatch Γ hTF r
    let q (x : nativeTruncatedDirichlet Γ r) : Y :=
      ⟨projection (nativeSurfaceGroup Γ hTF) x.val, mem_image_of_mem _ x.property.1⟩
    let S := range (fun x : range R => q x.val)
    Nonempty (Hatcher.StrongDeformationRetract
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y))) := by
  classical
  let z := UpperHalfPlane.I
  let G := nativeSurfaceGroup Γ hTF
  let K := nativeTruncatedDirichlet Γ r
  let Y := nativeRadiusPatch Γ hTF r
  let _ : T2Space (OrbitSurface G) := native_t2Space G
  have hKClosed : IsClosed K := by
    have hCell : nativeClosedDirichlet Γ = ⋂ a : Γ, {x : ℍ | dist x z ≤ dist x (a • z)} := by
      ext x; simp [nativeClosedDirichlet, z]
    change IsClosed (closedBall z r ∩ nativeClosedDirichlet Γ)
    rw [hCell]
    exact isClosed_closedBall.inter (isClosed_iInter (fun a =>
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall z r).of_isClosed_subset hKClosed inter_subset_left)
  let q : C(K, Y) := ⟨fun x => ⟨projection G x.val, mem_image_of_mem _ x.property.1⟩,
    ((continuous_projection G).comp continuous_subtype_val).subtype_mk _⟩
  have hSurj : Function.Surjective q := by
    intro y
    have hy : y.val ∈ nativeRadiusPatch Γ hTF r := y.property
    rw [← projection_image_nativeTruncatedDirichlet Γ hTF r] at hy
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let Q : C(unitInterval × K, unitInterval × Y) :=
    ⟨fun p => (p.1, q p.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQSurj : Function.Surjective Q := by
    rintro ⟨t, y⟩
    obtain ⟨x, rfl⟩ := hSurj y
    exact ⟨(t, x), rfl⟩
  have hQuot : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous hQSurj Q.continuous
  obtain ⟨L, hL⟩ := klein_image_nativeTruncatedDirichlet Γ hTF r hr.le
  have hConv : Convex ℝ (klein '' K) := by
    rw [hL]
    exact (convex_closedBall _ _).inter (convex_affineRegion _)
  let H₀ (p : unitInterval × K) := kleinSegment p.2.val (R p.2).val p.1
  have hMem (p : unitInterval × K) : H₀ p ∈ K := by
    have hImage : klein (H₀ p) ∈ klein '' K := by
      change klein (kleinSegment p.2.val (R p.2).val p.1) ∈ klein '' K
      rw [klein_kleinSegment]
      exact hConv (mem_image_of_mem klein p.2.property) (mem_image_of_mem klein (R p.2).property)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring)
    change H₀ p ∈ klein ⁻¹' (klein '' K) at hImage
    rwa [Set.preimage_image_eq _ klein_injective] at hImage
  have hH₀ : Continuous H₀ := by
    have ht : Continuous (fun p : unitInterval × K => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hLeft : Continuous (fun p : unitInterval × K => klein p.2.val) :=
      continuous_klein.comp (continuous_subtype_val.comp continuous_snd)
    have hRight : Continuous (fun p : unitInterval × K => klein (R p.2).val) :=
      continuous_klein.comp (continuous_subtype_val.comp (R.continuous.comp continuous_snd))
    exact kleinHomeomorph.symm.continuous.comp
      ((((continuous_const.sub ht).smul hLeft).add (ht.smul hRight)).subtype_mk _)
  let F : C(unitInterval × K, K) := ⟨fun p => ⟨H₀ p, hMem p⟩, hH₀.subtype_mk _⟩
  have hFfix (t : unitInterval) (x : K) (hx : R x = x) : F (t, x) = x := by
    apply Subtype.ext
    change kleinSegment x.val (R x).val t = x.val
    rw [hx, kleinSegment_same]
  have hFzero (x : K) : F (0, x) = x := Subtype.ext (kleinSegment_zero _ _)
  have hFone (x : K) : F (1, x) = R x := Subtype.ext (kleinSegment_one _ _)
  have hFiber (t : unitInterval) (x y : K) (he : q x = q y) : q (F (t, x)) = q (F (t, y)) := by
    by_cases hn : x = y
    · rw [hn]
    · have hx := hRFibre x y hn (congrArg Subtype.val he)
      have hy := hRFibre y x (Ne.symm hn) (congrArg Subtype.val he.symm)
      rw [hFfix _ _ hx, hFfix _ _ hy, he]
  let select (y : Y) : K := Classical.choose (hSurj y)
  have hSelect (y : Y) : q (select y) = y := Classical.choose_spec (hSurj y)
  let H (p : unitInterval × Y) : Y := q (F (p.1, select p.2))
  have hH (t : unitInterval) (x : K) : H (t, q x) = q (F (t, x)) :=
    hFiber t _ _ (hSelect (q x))
  have hCont : Continuous H := by
    apply hQuot.continuous_iff.mpr
    have he : H ∘ Q = q ∘ F := funext fun p => hH p.1 p.2
    rw [he]
    exact q.continuous.comp F.continuous
  let endMap : C(Y, Y) := ⟨fun y => H (1, y), hCont.comp (continuous_const.prodMk continuous_id)⟩
  let S := range (fun x : range R => q x.val)
  let inc : C(S, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hEnd (x : K) : endMap (q x) = q (R x) := (hH 1 x).trans (congrArg q (hFone x))
  have hEndMem (y : Y) : endMap y ∈ S := by
    obtain ⟨x,rfl⟩ := hSurj y
    exact ⟨⟨R x,mem_range_self x⟩,(hEnd x).symm⟩
  let R' : C(Y, S) := ⟨fun y => ⟨endMap y, hEndMem y⟩, endMap.continuous.subtype_mk hEndMem⟩
  have hFix (t : unitInterval) (y : Y) (hy : y ∈ S) : H (t, y) = y := by
    obtain ⟨⟨w,⟨x,rfl⟩⟩,rfl⟩ := hy
    rw [hH, hFfix t (R x) (hRid x)]
  refine ⟨{retract := R', retract_inclusion := ?_, deformation := ?_}⟩
  · apply ContinuousMap.ext
    intro y
    exact Subtype.ext (hFix 1 y.val y.property)
  · refine
      { toFun := H
        continuous_toFun := hCont
        map_zero_left := ?_
        map_one_left := fun _ => rfl
        prop' := ?_ }
    · intro y
      obtain ⟨x, rfl⟩ := hSurj y
      rw [hH, hFzero]
      rfl
    · rintro t y ⟨s, rfl⟩
      exact hFix t s.val s.property

#print axioms nativeRadiusPatch_strongDeformationRetract_range

/-- The same original patch strongly retracts to a subset of its actual
projected spherical and paired affine boundary, with no altered quotient. -/
theorem exists_nativeRadiusPatch_boundary_strongDeformationRetract {r : ℝ} (hr : 0 < r)
    (hP : nativeRadiusPatch Γ hTF r ≠ univ) :
    let Y := nativeRadiusPatch Γ hTF r
    ∃ S : Set Y, Nonempty (Hatcher.StrongDeformationRetract
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y))) ∧
      ∀ y ∈ S, ∃ x : nativeTruncatedDirichlet Γ r,
        (x.val ∈ sphere UpperHalfPlane.I r ∨
          ∃ a : Γ, a ≠ 1 ∧ dist x.val UpperHalfPlane.I = dist x.val (a • UpperHalfPlane.I)) ∧
        projection (nativeSurfaceGroup Γ hTF) x.val = y.val := by
  obtain ⟨R,hId,hFibre,hEnd⟩ := exists_nativeTruncated_collapse_fixing_fibres Γ hTF hr hP
  let Y := nativeRadiusPatch Γ hTF r
  let q (x : nativeTruncatedDirichlet Γ r) : Y :=
    ⟨projection (nativeSurfaceGroup Γ hTF) x.val, mem_image_of_mem _ x.property.1⟩
  let S := range (fun x : range R => q x.val)
  refine ⟨S,nativeRadiusPatch_strongDeformationRetract_range Γ hTF hr R hId hFibre,?_⟩
  intro y hy
  obtain ⟨⟨w,⟨x,rfl⟩⟩,h⟩ := hy
  exact ⟨R x,hEnd x,congrArg Subtype.val h⟩

end WP.V5.Stage1.CoherentLift
