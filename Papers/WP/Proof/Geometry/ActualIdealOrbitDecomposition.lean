import Papers.WP.Proof.Geometry.ActualCycleHorocycleStrips

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- An open part of a genuine high strip lies in the topological interior of the
original tile. The statement concerns the original upper half-plane topology. -/
theorem high_strip_mem_interior (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (a : Γ)
    (P : SL(2, ℝ)) (l r Y : ℝ)
    (hstrip : ∀ u : ℍ, Y < u.im →
      (P • u ∈ dirichletTile Γ o a ↔ u.re ∈ Icc l r))
    (u : ℍ) (hu : Y < u.im) (hx : u.re ∈ Ioo l r) :
    P • u ∈ interior (dirichletTile Γ o a) := by
  let U : Set ℍ := {z | Y < (P⁻¹ • z).im ∧
    l < (P⁻¹ • z).re ∧ (P⁻¹ • z).re < r}
  have hr := UpperHalfPlane.continuous_re.comp (continuous_const_smul P⁻¹)
  have hi := UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)
  have hopen : IsOpen U := (isOpen_lt continuous_const hi).inter
    ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))
  have hsub : U ⊆ dirichletTile Γ o a := by
    intro z hz
    have hh := (hstrip (P⁻¹ • z) hz.1).mpr ⟨hz.2.1.le, hz.2.2.le⟩
    simpa only [smul_inv_smul] using hh
  exact interior_maximal hsub hopen (by
    change Y < (P⁻¹ • (P • u)).im ∧
      l < (P⁻¹ • (P • u)).re ∧ (P⁻¹ • (P • u)).re < r
    simpa only [inv_smul_smul] using And.intro hu (And.intro hx.1 hx.2))

/-- Every actual tile whose vertex is the selected pole has its own positive-width
high strip in the SAME pole frame. Its data are obtained from the original polygon. -/
theorem exists_identifying_tile_strip (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (P : SL(2, ℝ))
    (a : Γ) (j : Fin (dirichletVertices Γ o F).card)
    (haj : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD j) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    ∃ l r Y : ℝ, l < r ∧ 0 < Y ∧ ∀ u : ℍ, Y < u.im →
      (P • u ∈ dirichletTile Γ o a ↔ u.re ∈ Icc l r) := by
  let Q := (a : SL(2, ℝ))⁻¹ * P
  have hj : orderedDirichletVertex Γ o F hD j ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact dirichletVertices_norm_le_one Γ hf o F hD _
      (dirichletVertexEnumeration Γ o F hD j).2
  have hp : orderedDirichletVertex Γ o F hD j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
    have hh := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))⁻¹) haj
    rw [kleinAction_inv_closedDisk _ hj] at hh
    rw [show Q = (a : SL(2, ℝ))⁻¹ * P from rfl,
      slKleinAction_mul_closed _ _ (by simp)]
    exact hh
  obtain ⟨hw, Y, hY, hc⟩ := exists_ideal_corner_high_strip Γ hf o F hD j Q hp
  refine ⟨idealCornerLeft Γ o F hD j Q, idealCornerRight Γ o F hD j Q,
    Y, hw, hY, ?_⟩
  intro u hu
  have hh := hc (Q • u) (by simpa only [inv_smul_smul] using hu)
  simp only [inv_smul_smul] at hh
  change P • u ∈ a • dirichletCell Γ o ↔ _
  rw [mem_smul_set_iff_inv_smul_mem]
  change (a : SL(2, ℝ))⁻¹ • (P • u) ∈ dirichletCell Γ o ↔ _
  simpa only [Q, mul_smul, mem_Icc] using hh

/-- Actual periodic cycle tiles exhaust every genuine identifying group label.
A real point outside the countable endpoint set lies in two genuine tile interiors;
original interior disjointness identifies their GROUP labels exactly. -/
theorem ideal_identifying_tile_decomposition (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (s : ℝ)
    (hform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        unipotent s ∨
      inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        -unipotent s)
    (a : Γ) (j : Fin (dirichletVertices Γ o F).card)
    (haj : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD j) = orderedDirichletVertex Γ o F hD i) :
    ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD i ∧ ∃ t : ℤ,
      a = periodicCycleTile Γ hf o F hD i k t := by
  obtain ⟨hs, hp, Y, hY, htiles⟩ := exists_periodic_cycle_strips Γ hf o F hD i P hPole s hform
  obtain ⟨l, r, Ya, hw, hYa, ha⟩ := exists_identifying_tile_strip Γ hf o F hD P a j
    (haj.trans hPole)
  obtain ⟨x, hx, k, hk, t, hxt⟩ :=
    WP.Geometry.PeriodicIntervalChains.exists_open_piece_meeting
      (cycleStripEndpoint Γ hf o F hD i P) (actualVertexPeriod Γ hf o F hD i)
      (actualVertexPeriod_pos Γ hf o F hD i) s hs hp l r hw
  let H := max Y Ya+1
  have hH : 0 < H := by dsimp only [H]; linarith [le_max_left Y Ya]
  let u : ℍ := ⟨⟨x, H⟩, hH⟩
  have hu : Y < u.im := by change Y < H; dsimp only [H]; linarith [le_max_left Y Ya]
  have hua : Ya < u.im := by change Ya < H; dsimp only [H]; linarith [le_max_right Y Ya]
  have hai := high_strip_mem_interior Γ o a P l r Ya ha u hua hx
  have hti := high_strip_mem_interior Γ o (periodicCycleTile Γ hf o F hD i k t) P
    _ _ Y (htiles k hk t) u hu hxt
  refine ⟨k, hk, t, ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (interiors_dirichletTiles_disjoint Γ o hne)) hai hti

/-- The exact inverse action of a periodic tile records its original cycle index. -/
theorem periodicCycleTile_inverse_pole (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) (t : ℤ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      ((periodicCycleTile Γ hf o F hD i k t)⁻¹ : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) =
        orderedDirichletVertex Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i) := by
  let w := orderedDirichletVertex Γ o F hD i
  have hw : ‖w‖ ≤ 1 := dirichletVertices_norm_le_one Γ hf o F hD _
    (dirichletVertexEnumeration Γ o F hD i).2
  let S := kleinBoundaryStabilizer Γ w hw
  have hW : actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) ∈ S :=
    actualVertexCycle_word_fixes_vertex Γ hf o F hD i
  have hpow := S.inv_mem (S.zpow_mem hW t)
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
    (((actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i))^t)⁻¹ : SL(2, ℝ))) w
      = w at hpow
  unfold periodicCycleTile
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [mul_inv_rev, inv_inv, slKleinAction_mul_closed _ _ (by simpa using hw),
    Subgroup.coe_zpow, hpow]
  exact actualVertexWord_action Γ hf o F hD i k

/-- The Γ-orbit of this original ideal vertex among the original polygon vertices is
EXACTLY its smallest actual ν-cycle, not merely contained in it. -/
theorem actual_ideal_orbit_iff_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (s : ℝ)
    (hform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        unipotent s ∨
      inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        -unipotent s) (j : Fin (dirichletVertices Γ o F).card) :
    (∃ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD j) ↔
    ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD i ∧
      (actualVertexCycle Γ hf o F hD)^[k] i = j := by
  have hi : orderedDirichletVertex Γ o F hD i ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact dirichletVertices_norm_le_one Γ hf o F hD _
      (dirichletVertexEnumeration Γ o F hD i).2
  constructor
  · rintro ⟨a, ha⟩
    have hh := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))⁻¹) ha
    rw [kleinAction_inv_closedDisk _ hi] at hh
    obtain ⟨k, hk, t, ht⟩ := ideal_identifying_tile_decomposition Γ hf o F hD i P hPole s hform
      a⁻¹ j hh.symm
    refine ⟨k, hk, orderedDirichletVertex_injective Γ o F hD ?_⟩
    have haction := periodicCycleTile_inverse_pole Γ hf o F hD i k t
    rw [← ht, Subgroup.coe_inv, inv_inv] at haction
    exact haction.symm.trans ha
  · rintro ⟨k, _, rfl⟩
    exact ⟨actualVertexWord Γ hf o F hD i k, actualVertexWord_action Γ hf o F hD i k⟩

end WP.Geometry.HyperbolicDirichlet
