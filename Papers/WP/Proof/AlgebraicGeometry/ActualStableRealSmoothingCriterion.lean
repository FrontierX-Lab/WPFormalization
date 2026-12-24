import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealTransverseTest

/-! Approximation of stable curves from the first-order smoothing of each node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity


open WP.Geometry.Prestable PencilSlice StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "A" => TrivSqZeroExt ℂ ℂ
local notation "D" => Spec (CommRingCat.of (A))
local notation "red" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)))
local notation "d₀" => Spec.algebraMap ℂ (TrivSqZeroExt ℂ ℂ)


open StableReal
variable {g n : ℕ} (hr : 2 < 2 * g + n)

/-- A single deformation per node suffices. No simultaneous choice of smoothings is needed. -/
theorem of_node_deformations
    (deform : ∀ (F : StableMarkedCurveFamily K g n) (z : K ⟶ F.prestable.curve),
      z ≫ F.prestable.projection = 𝟙 _ →
      ¬ SmoothAt F.prestable.projection (z (IsLocalRing.closedPoint ℂ)) →
      ∃ (L : StableMarkedCurveFamily D g n) (b : F.prestable.curve ⟶ L.prestable.curve),
        IsPullback b F.prestable.projection L.prestable.projection red ∧
        (∀ j, F.prestable.marks j ≫ b = red ≫ L.prestable.marks j) ∧
        ¬ ∃ t : D ⟶ L.prestable.curve,
          red ≫ t = z ≫ b ∧ t ≫ L.prestable.projection = 𝟙 _) :
    SmoothApproximation hr := by
  apply approximation
  intro i
  dsimp only
  intro y hy hs
  let B := families hr i
  let F := B.family
  let p := F.prestable.projection
  let _ : LocallyOfFinitePresentation p := F.prestable.lfp
  let _ : Smooth B.ground := SmoothOfRelativeDimension.smooth (WP.dimension g n) _
  let _ : IsLocallyNoetherian B.base := LocallyOfFiniteType.isLocallyNoetherian B.ground
  let v := y ≫ inc F
  let s := v ≫ p
  let z : K ⟶ pullback p s := pullback.lift v (𝟙 _) (Category.id_comp _).symm
  have hv : v (IsLocalRing.closedPoint ℂ) ∉ p.smoothLocus := by
    have h : v (IsLocalRing.closedPoint ℂ) ∈ Set.range (inc F) := ⟨_, rfl⟩
    rw [inc_range] at h
    exact h
  have he : s ≫ B.ground = 𝟙 _ := by
    change y ≫ (inc F ≫ p) ≫ B.ground = 𝟙 _ at hy
    simpa only [s, v, Category.assoc] using hy
  obtain ⟨L, b, hb, hm, hn⟩ := deform (cartesianStableFamily F s) z
    (pullback.lift_snd _ _ _) (nonsmooth_fibre_mark F v hv)
  obtain ⟨t, ht, no⟩ := transverse_test (families hr) i s he z (pullback.lift_snd _ _ _)
    L b hb hm hn (covers hr d₀ L)
  have ht' : red ≫ t = y ≫ projection F := ht.trans (Category.assoc _ _ _)
  obtain ⟨c, hc, hc'⟩ := dual_smooth_lift (projection F) y hs t ht'
  apply no
  refine ⟨c ≫ inc F, ?_, ?_⟩
  · rw [← Category.assoc, hc]
    exact (show z ≫ pullback.fst p s = v from pullback.lift_fst _ _ _).symm
  · rw [Category.assoc]; exact hc'

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
