import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialCoorientationFrameInvariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPeriodicCoorientation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNWallContactCompleteness
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSignedLambdaVariation

/-! The physical side coefficient of an actual marked twist dart is the
original cuff-period rate in its literal positive normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CutTree WP.V5.Local.Joint
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet

private theorem opposite_of_oriented_signs {s ε x y : ℝ}
    (hs : s = 1 ∨ s = -1) (he : ε = 1 ∨ ε = -1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : 0 < x ↔ s = ε) (hY : 0 < y ↔ s = -ε) :
    (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) := by
  have hP : (1 : ℝ) ≠ -1 := by norm_num
  have hN : (-1 : ℝ) ≠ 1 := hP.symm
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;>
    simp only [neg_neg,hP,hN,iff_false,iff_true] at hX hY <;> grind

/-- For every exact marked crossing of the same cuff, its signed insertion
agrees with the physical period coefficient in any positive frame of that lift. -/
theorem actual_origin_fn_periodic_cut_contact_coefficients
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {c₀ c₁ : Vertex Γ cut} (hne : c₀ ≠ c₁)
    (h₀ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₀))
    (h₁ : L.val ⊆ frontier (CutTree.componentRegion Γ cut c₁)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (g : Deck Γ) (D : SL(2, ℝ)) (_hD : project D = (g : PSL2))
        {v w : Vertex Γ cut} (p : (dualGraph Γ cut).Walk v w) (_hp : p.IsPath)
        (d : (dualGraph Γ cut).Dart) (_hd : d ∈ p.darts)
        (_hWall : actualOriginCutDartWall cut d = moveWall Γ cut g L)
        (s : ℝ) (_hDir : (s = 1 ∧ g • c₀ = d.fst ∧ g • c₁ = d.snd) ∨
          (s = -1 ∧ g • c₁ = d.fst ∧ g • c₀ = d.snd))
        (M N B : SL(2, ℝ)) (ℓ : ℝ) (_hℓ : 0 < ℓ)
        (_hB : project ((D * Q) * diagonal ℓ * (D * Q)⁻¹) =
          project (B * diagonal ℓ * B⁻¹)),
        let A := D * Q
        let x := actualOriginCuspRowPosition (M * A)
        let y := actualOriginCuspRowPosition (N * A)
        (M * A) 1 0 ≠ 0 → (N * A) 1 0 ≠ 0 → x ≠ 0 → y ≠ 0 →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (finiteKleinIdeal x) ∈
          closure (klein '' CutTree.componentRegion Γ cut v) →
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (finiteKleinIdeal y) ∈
          closure (klein '' CutTree.componentRegion Γ cut w) →
        actualOriginCuffLambdaInsertion M N (A,s) =
          actualOriginCoorientedCrossingRate ε (actualOriginCuspRowPosition (M * B))
            (actualOriginCuspRowPosition (N * B)) := by
  obtain ⟨ε,hε,hRate⟩ := actual_origin_fn_lifted_cuff_coorientation_in_actual_frames
    Γ cut hs L Q hQ hne h₀ h₁
  refine ⟨ε,hε,?_⟩
  intro g D hD v w p hp d hd hWall s hDir M N B ℓ hℓ hB A x y hM hN hx hy hX hY
  obtain ⟨hSx,hSy⟩ := hRate g D hD p hp d hd hWall s x y hx hy hDir hX hY
  have hs' : s = 1 ∨ s = -1 := hDir.imp And.left And.left
  have hOpp := opposite_of_oriented_signs hs' hε hx hy hSx hSy
  have hProd : x*y < 0 := hOpp.elim (fun h => mul_neg_of_neg_of_pos h.1 h.2)
    (fun h => mul_neg_of_pos_of_neg h.2 h.1)
  have hxy : x ≠ y := hOpp.elim (fun h => (h.1.trans h.2).ne)
    (fun h => (h.1.trans h.2).ne.symm)
  have hMX : (M * A) 1 1 = -x * (M * A) 1 0 := by
    change _ = -(-((M*A) 1 1 / (M*A) 1 0)) * _
    rw [neg_neg,div_mul_cancel₀ _ hM]
  have hNY : (N * A) 1 1 = -y * (N * A) 1 0 := by
    change _ = -(-((N*A) 1 1 / (N*A) 1 0)) * _
    rw [neg_neg,div_mul_cancel₀ _ hN]
  rw [actual_origin_fn_cuff_lambda_insertion_axis_readout M N A s x y hxy hM hN hMX hNY,
    actual_origin_fn_axial_rate_with_coorientation s ε x y hs' hε hx hy hSx hSy,
    actual_origin_fn_cooriented_crossing_rate_frame_invariant A B M N ℓ ε hℓ hB,
    actualOriginCoorientedCrossingRate,ite_eq_left hProd]

/-- An original contact outside the marked side path contributes precisely zero. -/
theorem actual_origin_fn_contact_rate_zero_off_side_path
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ) (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (Q : SL(2, ℝ)) (hQ : L.val = range (conjugateAxis Q))
    {v w : Vertex Γ cut} (p : (dualGraph Γ cut).Walk v w) (hp : p.IsPath)
    (hOff : L ∉ p.darts.map (actualOriginCutDartWall cut))
    (ε : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hX : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈
      closure (klein '' CutTree.componentRegion Γ cut v))
    (hY : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal y) ∈
      closure (klein '' CutTree.componentRegion Γ cut w)) :
    actualOriginCoorientedCrossingRate ε x y = 0 := by
  rw [actualOriginCoorientedCrossingRate,ite_eq_right]
  intro hxy
  apply hOff
  apply (actual_origin_fn_wall_on_path_iff_axial_poles_opposite
    Γ cut hCut L Q hQ p hp hx hy hX hY).mpr
  exact (mul_neg_iff.mp hxy).elim (fun h => Or.inr ⟨h.2,h.1⟩) Or.inl

end WP.V5.Brownian.BC
