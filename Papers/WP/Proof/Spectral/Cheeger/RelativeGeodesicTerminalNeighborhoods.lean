import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Tactic.Linarith
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts
import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic.FinCases

/-! Neighborhoods for the terminal color argument on a half-plane atlas.
Cuffs may occupy arbitrary subsets of the boundary and null-disk remnants
may add finitely many interior points. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Spectral.RelativeGeodesic

abbrev ComplexClosedHalfPlane := {z : ℂ // 0 ≤ z.im}

private theorem exists_halfPlane_ball_positive_ne (z : ℂ) (hz : 0 ≤ z.im)
    (ε : ℝ) (hε : 0 < ε) : ∃ w ∈ ball z ε, 0 < w.im ∧ w ≠ z := by
  let w : ℂ := z + (↑(ε / 2) : ℂ) * Complex.I
  have hε' : 0 < ε / 2 := by linarith
  have hIm : w.im = z.im + ε / 2 := by simp [w, Complex.mul_im]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [mem_ball, Complex.dist_eq]
    change ‖z + (↑(ε / 2) : ℂ) * Complex.I - z‖ < ε
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hε']
    linarith
  · rw [hIm]
    linarith
  · intro hw
    have he := congrArg Complex.im hw
    rw [hIm] at he
    linarith

private theorem halfPlane_nonnegative_subset_closure_positive :
    {z : ℂ | 0 ≤ z.im} ⊆ closure {z : ℂ | 0 < z.im} := by
  intro z hz
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w, hw, hp, _⟩ := exists_halfPlane_ball_positive_ne z hz ε hε
  refine ⟨w, hp, ?_⟩
  rw [dist_comm z w]
  exact hw

private theorem complex_ball_sdiff_center_preconnected (z : ℂ) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball z r \ {z}) := by
  let f := OpenPartialHomeomorph.univBall z r
  have hAll : f.source = univ := OpenPartialHomeomorph.univBall_source z r
  have hf : Continuous f := OpenPartialHomeomorph.continuous_univBall z r
  have hin := (f.isOpenEmbedding hAll).injective
  have hImage : f '' (univ : Set ℂ) = ball z r := by
    rw [← hAll, f.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target z hr
  have h0 : f 0 = z := OpenPartialHomeomorph.univBall_apply_zero z r
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hPath : IsPathConnected ({(0 : ℂ)}ᶜ) :=
    isPathConnected_compl_singleton_of_one_lt_rank hRank 0
  have hConn := hPath.isConnected.isPreconnected.image f hf.continuousOn
  rwa [compl_eq_univ_sdiff, image_sdiff hin, hImage, image_singleton, h0] at hConn

private theorem halfPlane_ball_interior_preconnected (z : ℂ) (r : ℝ) :
    IsPreconnected (((↑) : ComplexClosedHalfPlane → ℂ) ⁻¹'
      (ball z r ∩ {w : ℂ | 0 < w.im})) := by
  have hConv : Convex ℝ (ball z r ∩ {w : ℂ | 0 < w.im}) :=
    (convex_ball z r).inter (convex_halfSpace_im_gt 0)
  have hClosed : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
  apply hConv.isPreconnected.preimage_of_isClosedMap Subtype.val_injective hClosed.isClosedMap_subtype_val
  intro w hw
  have hPos : 0 < w.im := hw.2
  exact ⟨⟨w, hPos.le⟩, rfl⟩

/-- Every open neighborhood in the closed half-plane contains an open
neighborhood whose complement of the prescribed ignored points is preconnected. -/
theorem exists_halfPlane_neighborhood_sdiff_preconnected
    (V J P : Set ComplexClosedHalfPlane) (hV : IsOpen V)
    (hP : P.Finite) (hJ : J ⊆ {z | z.val.im = 0} ∪ P)
    (x : ComplexClosedHalfPlane) (hx : x ∈ V) :
    ∃ U : Set ComplexClosedHalfPlane,
      IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ IsPreconnected (U \ J) ∧ (U \ J).Nonempty := by
  classical
  let π : ComplexClosedHalfPlane → ℂ := Subtype.val
  have hIn : IsInducing π := IsInducing.subtypeVal
  obtain ⟨W, hW, heW⟩ := hIn.isOpen_iff.mp hV
  let F := π '' (P \ {x})
  have hF : F.Finite := (hP.subset sdiff_subset).image π
  have hxF : x.val ∉ F := by
    rintro ⟨y, hy, hxy⟩
    apply hy.2
    exact Subtype.ext hxy
  have hxW : x.val ∈ W := by rw [← heW] at hx; exact hx
  let O := W \ F
  have hO : IsOpen O := hW.sdiff hF.isClosed
  have hxO : x.val ∈ O := ⟨hxW, hxF⟩
  have hOut {w : ComplexClosedHalfPlane} (hw : w.val ∈ O) (h : w ∈ P) : w = x := by
    by_contra hn
    exact hw.2 ⟨w, ⟨h, hn⟩, rfl⟩
  have hClosed : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
  by_cases hPos : 0 < x.val.im
  · have hPosOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hOp := hO.inter hPosOpen
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hOp x.val ⟨hxO, hPos⟩
    let U := π ⁻¹' ball x.val ε
    have hUV : U ⊆ V := by
      rw [← heW]
      exact fun _ h => (hεO h).1.1
    have hRange : ball x.val ε ⊆ range π := fun w hw => ⟨⟨w, (hεO hw).2.le⟩, rfl⟩
    have hOnly {w : ComplexClosedHalfPlane} (hw : w ∈ U) (h : w ∈ J) : w = x := by
      rcases hJ h with he | hP'
      · exact False.elim ((hεO hw).2.ne' he)
      · exact hOut (hεO hw).1 hP'
    refine ⟨U, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hε, hUV, ?_, ?_⟩
    · by_cases hJx : x ∈ J
      · have hEq : U \ J = π ⁻¹' (ball x.val ε \ {x.val}) := by
          ext w
          constructor
          · intro hw
            refine ⟨hw.1, ?_⟩
            intro h
            have he : w = x := Subtype.ext h
            exact hw.2 (he.symm ▸ hJx)
          · intro hw
            exact ⟨hw.1, fun h => hw.2 (congrArg Subtype.val (hOnly hw.1 h))⟩
        rw [hEq]
        exact (complex_ball_sdiff_center_preconnected x.val ε hε).preimage_of_isClosedMap
          Subtype.val_injective hClosed.isClosedMap_subtype_val (sdiff_subset.trans hRange)
      · have hEq : U \ J = U := sdiff_eq_left.mpr (disjoint_left.mpr
          (fun w hw h => hJx ((hOnly hw h) ▸ h)))
        rw [hEq]
        exact (convex_ball _ _).isPreconnected.preimage_of_isClosedMap
          Subtype.val_injective hClosed.isClosedMap_subtype_val hRange
    · obtain ⟨w, hw, hp, hne⟩ := exists_halfPlane_ball_positive_ne x.val x.property ε hε
      let y : ComplexClosedHalfPlane := ⟨w, hp.le⟩
      exact ⟨y, hw, fun hj => hne (congrArg Subtype.val (hOnly hw hj))⟩
  · obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x.val hxO
    let U := π ⁻¹' ball x.val ε
    let T := π ⁻¹' (ball x.val ε ∩ {w : ℂ | 0 < w.im})
    have hUV : U ⊆ V := by rw [← heW]; exact fun _ h => (hεO h).1
    have hSub : T ⊆ U \ J := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      intro h
      rcases hJ h with he | hP'
      · exact hw.2.ne' he
      · exact hPos ((hOut (hεO hw.1) hP') ▸ hw.2)
    refine ⟨U, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hε, hUV, ?_, ?_⟩
    · apply (halfPlane_ball_interior_preconnected x.val ε).subset_closure hSub
      intro w hw
      rw [hIn.closure_eq_preimage_closure_image]
      have hImage : π '' T = ball x.val ε ∩ {w : ℂ | 0 < w.im} := by
        apply image_preimage_eq_of_subset
        intro w' hw'
        exact ⟨⟨w', hw'.2.le⟩, rfl⟩
      rw [hImage]
      apply _root_.mem_closure_iff.mpr
      intro Z hZ hwZ
      obtain ⟨y, hy, hPosY⟩ :=
        (_root_.mem_closure_iff.mp (halfPlane_nonnegative_subset_closure_positive w.property))
          (Z ∩ ball x.val ε) (hZ.inter isOpen_ball) ⟨hwZ, hw.1⟩
      exact ⟨y, hy.1, hy.2, hPosY⟩
    · obtain ⟨w, hw, hp, _⟩ := exists_halfPlane_ball_positive_ne x.val x.property ε hε
      exact ⟨⟨w, hp.le⟩, hSub ⟨hw, hp⟩⟩

/-- Transport the genuine neighborhood result through each actual selected
half-plane chart. This gives the local connectedness condition used by
the terminal side-color construction. -/
theorem terminal_off_wall_neighborhoods_of_halfCharts
    {X : Type*} [TopologicalSpace X]
    (B walls J P : Set X) (hWalls : IsClosed walls)
    (hP : P.Finite) (hJ : J ⊆ B ∪ P)
    (hChart : ∀ x : X, ∃ e : OpenPartialHomeomorph X ComplexClosedHalfPlane,
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).val.im = 0 ↔ y ∈ B) :
    ∀ x ∉ walls, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ Disjoint U walls ∧ IsPreconnected (U \ J) ∧ (U \ J).Nonempty := by
  intro x hx
  obtain ⟨e, hxe, hZeros⟩ := hChart x
  let V := e '' (e.source ∩ wallsᶜ)
  have hV : IsOpen V := e.isOpen_image_source_inter hWalls.isOpen_compl
  have hxV : e x ∈ V := mem_image_of_mem e ⟨hxe, hx⟩
  let J' := e '' (e.source ∩ J)
  let P' := e '' (e.source ∩ P)
  have hP' : P'.Finite := (hP.subset inter_subset_right).image e
  have hJ' : J' ⊆ {y | y.val.im = 0} ∪ P' := by
    rintro y ⟨z, hz, rfl⟩
    rcases hJ hz.2 with hB | hPz
    · exact Or.inl ((hZeros z hz.1).mpr hB)
    · exact Or.inr (mem_image_of_mem e ⟨hz.1, hPz⟩)
  obtain ⟨W, hW, hxW, hWV, hConn, hNonempty⟩ :=
    exists_halfPlane_neighborhood_sdiff_preconnected V J' P' hV hP' hJ' (e x) hxV
  have hVSource : V ⊆ e '' e.source := image_mono inter_subset_left
  have hWT : W ⊆ e.target := hWV.trans (hVSource.trans e.image_source_eq_target.subset)
  let U := e.symm '' W
  have hOpenU : IsOpen U := by
    have h := e.symm.isOpen_image_source_inter hW
    change IsOpen (e.symm '' (e.target ∩ W)) at h
    rwa [inter_eq_right.mpr hWT] at h
  refine ⟨U, hOpenU, ⟨e x, hxW, e.left_inv hxe⟩, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hWV hw
    rw [e.left_inv hz.1]
    exact hz.2
  · have hEq : e.symm '' (W \ J') = U \ J := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨mem_image_of_mem e.symm hw.1, ?_⟩
        intro hz
        have ht := hWT hw.1
        exact hw.2 ⟨e.symm w, ⟨e.map_target ht, hz⟩, e.right_inv ht⟩
      · rintro ⟨⟨w, hw, rfl⟩, hy⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rintro ⟨z, hz, rfl⟩
        exact hy ((e.left_inv hz.1).symm ▸ hz.2)
    rw [← hEq]
    exact ⟨hConn.image e.symm (e.symm.continuousOn.mono (sdiff_subset.trans hWT)),
      hNonempty.image e.symm⟩

/-- An ignored subset of the boundary and finitely many specified points
has dense complement in the original charted space. -/
theorem terminal_remnants_dense_compl_of_halfCharts
    {X : Type*} [TopologicalSpace X]
    (B J P : Set X) (hP : P.Finite) (hJ : J ⊆ B ∪ P)
    (hChart : ∀ x : X, ∃ e : OpenPartialHomeomorph X ComplexClosedHalfPlane,
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).val.im = 0 ↔ y ∈ B) :
    Dense Jᶜ := by
  classical
  intro x
  apply _root_.mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V, _, _, hApart, _, y, hy⟩ :=
    terminal_off_wall_neighborhoods_of_halfCharts B Uᶜ J P hU.isClosed_compl hP hJ hChart x
      (by simpa only [mem_compl_iff, not_not] using hx)
  refine ⟨y, ?_, hy.2⟩
  simpa only [mem_compl_iff, not_not] using (disjoint_left.mp hApart hy.1)

end WP.Spectral.RelativeGeodesic

/-! The terminal local connectedness property on the original actual finite cut. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology
open scoped MatrixGroups Manifold UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

private def terminalCoordinatePlane : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun z := ⟨z 1, z 0⟩
  invFun w := WithLp.toLp 2 ![w.im, w.re]
  left_inv z := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    change Continuous (fun z : EuclideanSpace ℝ (Fin 2) =>
      Complex.equivRealProdCLM.symm (z 1, z 0))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  continuous_invFun := by fun_prop

private def terminalCoordinateHalfPlane : EuclideanHalfSpace 2 ≃ₜ ComplexClosedHalfPlane :=
  terminalCoordinatePlane.subtype (fun _ => Iff.rfl)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C

include hs hd hz in
private theorem finiteCut_terminal_halfCharts (p : X) :
    ∃ e : OpenPartialHomeomorph X ComplexClosedHalfPlane,
      p ∈ e.source ∧ ∀ y ∈ e.source, (e y).val.im = 0 ↔ y ∈ boundary Γ C := by
  obtain ⟨o, ho⟩ := pieceDomain_interior_nonempty Δ F z hz
  obtain ⟨e, he, hp⟩ := compactConvexPositiveHalfPlaneChart_exists Γ C o
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) ho (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) p
  refine ⟨e.trans terminalCoordinateHalfPlane.toOpenPartialHomeomorph,
    ⟨hp, mem_univ _⟩, ?_⟩
  intro y hy
  change (e y).val 0 = 0 ↔ y ∈ boundary Γ C
  exact he.1 y hy.1

include hs hd hz in
/-- For a wall union and finitely many disk remnants on the actual finite-cut
piece, the chart component left after deleting the ignored set is
preconnected. This is the neighborhood hypothesis consumed by the native
terminal side-color construction. -/
theorem finiteCut_terminal_off_wall_neighborhoods
    (walls ignored points : Set X) (hWalls : IsClosed walls) (hPoints : points.Finite)
    (hIgnored : ignored ⊆ boundary Γ C ∪ points) :
    ∀ x ∉ walls, ∃ U, IsOpen U ∧ x ∈ U ∧ Disjoint U walls ∧ IsPreconnected (U \ ignored) := by
  intro x hx
  obtain ⟨U, hOpen, hMem, hApart, hConn, _⟩ :=
    terminal_off_wall_neighborhoods_of_halfCharts (boundary Γ C) walls ignored points
      hWalls hPoints hIgnored (finiteCut_terminal_halfCharts Δ F hs hd z hz) x hx
  exact ⟨U, hOpen, hMem, hApart, hConn⟩

include hs hd hz in
/-- On the same actual cut, deleting selected cuff remnants and finitely
many disk centers leaves a dense set. -/
theorem finiteCut_terminal_remnants_dense_compl
    (ignored points : Set X) (hPoints : points.Finite)
    (hIgnored : ignored ⊆ boundary Γ C ∪ points) : Dense ignoredᶜ :=
  terminal_remnants_dense_compl_of_halfCharts (boundary Γ C) ignored points hPoints hIgnored
    (finiteCut_terminal_halfCharts Δ F hs hd z hz)

end WP.Spectral.RelativeGeodesic
