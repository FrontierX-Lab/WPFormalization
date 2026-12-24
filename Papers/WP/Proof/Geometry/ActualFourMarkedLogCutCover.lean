import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutInNodeChart

/-! The nine original affine charts compare the actual simultaneous cut
with the original logarithmic node ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

instance originalLogCutChart_open (i j : Fin 3) :
    IsOpenImmersion (originalLogCutChart K i j) := by
  change IsOpenImmersion (nativeChart K j ≫ localInclusion K i)
  infer_instance

/-- The actual affine open in the given original base patch and homogeneous chart. -/
def originalLogCutAffine (a : Fin 3 × Fin 3) : (Total K).affineOpens :=
  let j := originalLogCutChart K a.1 a.2
  ⟨j ''ᵁ (⊤ : (Spec (nativeRing K a.2)).Opens),
    (isAffineOpen_top (Spec (nativeRing K a.2))).image_of_isOpenImmersion j⟩

theorem originalLogCutAffine_range (a : Fin 3 × Fin 3) :
    (originalLogCutAffine K a).1 = (originalLogCutChart K a.1 a.2).opensRange :=
  (originalLogCutChart K a.1 a.2).image_top_eq_opensRange

/-- The cover uses the original base open cover and the actual Cartesian local
comparison, followed by the original three homogeneous affine charts. -/
theorem originalLogCutAffine_cover : (⨆ a, (originalLogCutAffine K a).1) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, b, hb⟩ := (ThreePatchBase.openCover K).exists_eq (projection K x)
  change Fin 3 at i
  change ThreePatchBase.Patch K at b
  change ThreePatchBase.openPatch K i b = projection K x at hb
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := projection K) (g := ThreePatchBase.openPatch K i) x b hb.symm
  let e := localPullbackIso K i
  let y := e.inv z
  have hy : localInclusion K i y = x := by
    calc
      _ = (e.hom ≫ pullback.fst _ _) y :=
        (congrArg (fun f => f y) (localPullbackIso_total K i)).symm
      _ = x := by
        change pullback.fst (projection K) (ThreePatchBase.openPatch K i) (e.hom (e.inv z)) = x
        let P := pullback (projection K) (ThreePatchBase.openPatch K i)
        have hInv := congrArg (fun f : P ⟶ P => f z) e.inv_hom_id
        change e.hom (e.inv z) = z at hInv
        exact (congrArg (fun w => pullback.fst (projection K) (ThreePatchBase.openPatch K i) w)
          hInv).trans hz
  have hCover : y ∈ ⨆ j, familyChart K j := by
    rw [familyCharts_cover]
    exact Set.mem_univ y
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hCover
  rw [← nativeChart_range] at hj
  obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp hj
  apply Opens.mem_iSup.mpr
  refine ⟨(i, j), ?_⟩
  rw [originalLogCutAffine_range]
  refine ⟨p, ?_⟩
  change localInclusion K i (nativeChart K j p) = x
  rw [hp, hy]

end WP.Geometry.GlobalConormal
