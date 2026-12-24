import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homotopy.Lifting
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Local.CutTree.WallGerms
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement

/-! The signs of actual transverse crossings in the original Fermi chart and covering sheet. -/


/-! Signed crossing germs and points in the adjacent open parameter intervals. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology

namespace WP.Spectral.RelativeGeodesic

/-- A nonzero derivative at a zero supplies opposite strict signs in
one common real neighborhood. -/
theorem exists_signed_crossing_germ
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (t : ℝ) (ht : f t = 0)
    (hTransverse : deriv f t ≠ 0) :
    ∃ S ∈ 𝓝 t, ∀ a ∈ S, a < t → ∀ b ∈ S, t < b →
      (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0) := by
  rcases lt_or_gt_of_ne hTransverse with hneg | hpos
  · have hOpen : IsOpen {s | deriv f s < 0} := isOpen_lt hf.continuous_deriv_one continuous_const
    obtain ⟨r, hr, hIn⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hneg)
    refine ⟨ball t r, Metric.ball_mem_nhds _ hr, ?_⟩
    have hAnti : StrictAntiOn f (ball t r) :=
      strictAntiOn_of_deriv_neg (convex_ball _ _) hf.continuous.continuousOn
        fun x hx => hIn (interior_subset hx)
    intro a ha hat b hb htb
    exact Or.inr ⟨ht ▸ hAnti ha (mem_ball_self hr) hat,
      ht ▸ hAnti (mem_ball_self hr) hb htb⟩
  · have hOpen : IsOpen {s | 0 < deriv f s} := isOpen_lt continuous_const hf.continuous_deriv_one
    obtain ⟨r, hr, hIn⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hpos)
    refine ⟨ball t r, Metric.ball_mem_nhds _ hr, ?_⟩
    have hMono : StrictMonoOn f (ball t r) :=
      strictMonoOn_of_deriv_pos (convex_ball _ _) hf.continuous.continuousOn
        fun x hx => hIn (interior_subset hx)
    intro a ha hat b hb htb
    exact Or.inl ⟨ht ▸ hMono ha (mem_ball_self hr) hat,
      ht ▸ hMono (mem_ball_self hr) hb htb⟩

/-- Every real neighborhood meets both of the adjacent given open
intervals, with the crossing time excluded. -/
theorem exists_points_left_right_in_nhds
    {a t b : ℝ} (hat : a < t) (htb : t < b) {S : Set ℝ} (hs : S ∈ 𝓝 t) :
    (∃ l ∈ Ioo a t, l ∈ S) ∧ (∃ r ∈ Ioo t b, r ∈ S) := by
  obtain ⟨d, hd, hIn⟩ := Metric.mem_nhds_iff.mp hs
  let dl := min (d / 2) ((t - a) / 2)
  let dr := min (d / 2) ((b - t) / 2)
  have hl : 0 < dl := lt_min (by linarith) (by linarith)
  have hr : 0 < dr := lt_min (by linarith) (by linarith)
  refine ⟨⟨t - dl, ⟨?_, by linarith⟩, hIn ?_⟩,
    ⟨t + dr, ⟨by linarith, ?_⟩, hIn ?_⟩⟩
  · linarith [show dl ≤ (t - a) / 2 from min_le_right _ _]
  · rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hl]
    linarith [show dl ≤ d / 2 from min_le_left _ _]
  · linarith [show dr ≤ (b - t) / 2 from min_le_right _ _]
  · rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
    linarith [show dr ≤ d / 2 from min_le_left _ _]


end WP.Spectral.RelativeGeodesic

end


/-! Render a native lifted cut through the same covering lift of a compact
motion on the actual cut. -/

noncomputable section
set_option autoImplicit false

open Function
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Each original covering-lift time slice is an actual upstairs
homeomorphism. Its inverse is the lift of the downstairs inverse through
one point of the original sheet. -/
theorem CompactCutIsotopy.exists_coverLift_homeomorph
    (A : CompactCutIsotopy Γ C) (t : unitInterval) :
    ∃ e : ℍ ≃ₜ ℍ,
      (∀ x, e x = A.coverLift (t, x)) ∧
      (∀ (g : Γ) x, e (g • x) = g • e x) ∧
      ∀ x, OrbitSurface.projection Γ (e x) = A.map t.val (OrbitSurface.projection Γ x) := by
  let π := OrbitSurface.projection Γ
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let F : C(ℍ, ℍ) := ⟨fun z => A.coverLift (t, z),
    A.coverLift.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let p : C(ℍ, OrbitSurface Γ) := ⟨fun z => (A.map t.val).symm (π z),
    (A.map t.val).symm.continuous.comp (OrbitSurface.continuous_projection Γ)⟩
  let x : ℍ := UpperHalfPlane.I
  have hAnchor : π x = p (F x) := by
    change π x = (A.map t.val).symm (OrbitSurface.projection Γ (A.coverLift (t, x)))
    rw [A.coverLift_projected, (A.map t.val).symm_apply_apply]
  have : SimplyConnectedSpace ℍ := SimplyConnectedSpace.ofContractible ℍ
  obtain ⟨G, ⟨hG₀, hG⟩, _⟩ := cov.existsUnique_continuousMap_lifts p (F x) x hAnchor
  have hProjectG (z : ℍ) : π (G z) = (A.map t.val).symm (π z) := congrFun hG z
  have hLeft : LeftInverse G F := by
    have hEq : π ∘ (G ∘ F) = π ∘ id := by
      funext z
      calc
        π (G (F z)) = (A.map t.val).symm (π (F z)) := hProjectG (F z)
        _ = (A.map t.val).symm (A.map t.val (π z)) :=
          congrArg (A.map t.val).symm (A.coverLift_projected t z)
        _ = π z := (A.map t.val).symm_apply_apply _
    have hLift := cov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id hEq x hG₀
    exact fun z => congrFun hLift z
  have hRight : RightInverse G F := by
    have hEq : π ∘ (F ∘ G) = π ∘ id := by
      funext z
      calc
        π (F (G z)) = A.map t.val (π (G z)) := A.coverLift_projected t (G z)
        _ = A.map t.val ((A.map t.val).symm (π z)) := congrArg (A.map t.val) (hProjectG z)
        _ = π z := (A.map t.val).apply_symm_apply _
    have hStart : F (G (F x)) = F x := congrArg F hG₀
    have hLift := cov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id hEq (F x) hStart
    exact fun z => congrFun hLift z
  let e : ℍ ≃ₜ ℍ :=
    { toFun := F
      invFun := G
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨e, fun _ => rfl, A.coverLift_smul t, A.coverLift_projected t⟩


end WP.Spectral.RelativeGeodesic

end


/-! Upstairs rail formulas for the same compact isotopy already
constructed on the actual cut. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A downstairs radial motion whose longitudinal coordinate is fixed
has exactly the displayed real Fermi motion on its original covering lift. -/
theorem CompactCutIsotopy.coverLift_fermi_radial
    (M : CompactCutIsotopy Γ C) (frame : SL(2, ℝ)) (ρ : ℝ)
    (F : ℝ → ℝ ≃ₜ ℝ) (hZero : F 0 = Homeomorph.refl ℝ)
    (hContinuous : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hAction : ∀ t r s : ℝ, |r| < ρ →
      M.map t (OrbitSurface.projection Γ (frame • fermiPoint r s)) =
        OrbitSurface.projection Γ (frame • fermiPoint (F t r) s))
    (t : unitInterval) (r s : ℝ) (hr : |r| < ρ) :
    M.coverLift (t, frame • fermiPoint r s) = frame • fermiPoint (F t.val r) s := by
  let z := frame • fermiPoint r s
  let path (v : unitInterval) : ℍ := frame • fermiPoint (F v.val r) s
  have hPath : Continuous path := (continuous_const_smul frame).comp
    (fermiChart.symm.continuous.comp
      ((hContinuous.comp (continuous_subtype_val.prodMk continuous_const)).prodMk continuous_const))
  have hProj : OrbitSurface.projection Γ ∘ (fun v : unitInterval => M.coverLift (v, z)) =
      OrbitSurface.projection Γ ∘ path := by
    funext v
    rw [Function.comp_apply, M.coverLift_projected, Function.comp_apply]
    exact hAction v.val r s hr
  have hStart : path 0 = z := by
    simp only [path, z, show ((0 : unitInterval) : ℝ) = 0 from rfl, hZero, Homeomorph.refl_apply, id_eq]
  have hLift := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (M.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
    hPath hProj 0 ((M.coverLift_zero z).trans hStart.symm)
  exact congrFun hLift t

/-- The final rendering is a deck-equivariant homeomorphism of the
original universal cover with the exact recorded Fermi formula. -/
theorem CompactCutIsotopy.exists_fermi_rail_rendering
    (M : CompactCutIsotopy Γ C) (frame : SL(2, ℝ)) (ρ : ℝ)
    (F : ℝ → ℝ ≃ₜ ℝ) (hZero : F 0 = Homeomorph.refl ℝ)
    (hContinuous : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hAction : ∀ t r s : ℝ, |r| < ρ →
      M.map t (OrbitSurface.projection Γ (frame • fermiPoint r s)) =
        OrbitSurface.projection Γ (frame • fermiPoint (F t r) s)) :
    ∃ H : ℍ ≃ₜ ℍ,
      (∀ x, H x = M.coverLift (1, x)) ∧
      (∀ (δ : Γ) x, H (δ • x) = δ • H x) ∧
      (∀ x, OrbitSurface.projection Γ (H x) = M.map 1 (OrbitSurface.projection Γ x)) ∧
      ∀ r s : ℝ, |r| < ρ → H (frame • fermiPoint r s) = frame • fermiPoint (F 1 r) s := by
  obtain ⟨H, hH, hEquiv, hProj⟩ := M.exists_coverLift_homeomorph 1
  refine ⟨H, hH, hEquiv, hProj, ?_⟩
  intro r s hr
  rw [hH]
  exact M.coverLift_fermi_radial frame ρ F hZero hContinuous hAction 1 r s hr


end WP.Spectral.RelativeGeodesic

end


/-! A transverse crossing in an actual wall coordinate gives the strict
side signs used by the native chamber walk. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.ClusterHulls
open WP.Geometry.HyperbolicModel.FiniteCut

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- On each side of a global chart straightening a native wall, its Klein
affine value has a constant strict sign. The signs on the two sides differ. -/
theorem wallValue_opposite_of_opposite_coordinate
    (L : LiftedWall Γ cut) (e : ℍ ≃ₜ ℝ × ℝ)
    (hWall : ∀ z, (e z).1 = 0 ↔ z ∈ L.val)
    {x y : ℍ} (hx : (e x).1 < 0) (hy : 0 < (e y).1) :
    (wallValue Γ cut L x < 0 ∧ 0 < wallValue Γ cut L y) ∨
      (0 < wallValue Γ cut L x ∧ wallValue Γ cut L y < 0) := by
  let F : ℝ × ℝ → ℝ := wallValue Γ cut L ∘ e.symm
  have hF : Continuous F := (wallValue_continuous Γ cut L).comp e.symm.continuous
  have hZero (p : ℝ × ℝ) : F p = 0 ↔ p.1 = 0 := by
    rw [show F p = wallValue Γ cut L (e.symm p) from rfl, wallValue_eq_zero_iff,
      ← hWall, e.apply_symm_apply]
  let N := Iio (0 : ℝ) ×ˢ (univ : Set ℝ)
  let P := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hN : IsPreconnected N := ((convex_Iio _).prod convex_univ).isPreconnected
  have hP : IsPreconnected P := ((convex_Ioi _).prod convex_univ).isPreconnected
  have hN0 (p : ℝ × ℝ) (hp : p ∈ N) : F p ≠ 0 :=
    fun h => (show p.1 < 0 from hp.1).ne ((hZero p).mp h)
  have hP0 (p : ℝ × ℝ) (hp : p ∈ P) : F p ≠ 0 :=
    fun h => (show 0 < p.1 from hp.1).ne' ((hZero p).mp h)
  let z := e.symm (0, 0)
  have hz : z ∈ L.val := (hWall z).mp (by simp [z])
  obtain ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ :=
    wall_both_signs_in_neighborhood Γ cut L hz univ isOpen_univ (mem_univ _)
  have hu' : 0 < F (e u) := by simpa [F] using hu
  have hv' : F (e v) < 0 := by simpa [F] using hv
  have hu0 : (e u).1 ≠ 0 := fun h => hu'.ne' ((hZero _).mpr h)
  have hv0 : (e v).1 ≠ 0 := fun h => hv'.ne ((hZero _).mpr h)
  have hxN : e x ∈ N := ⟨hx, mem_univ _⟩
  have hyP : e y ∈ P := ⟨hy, mem_univ _⟩
  suffices h : (F (e x) < 0 ∧ 0 < F (e y)) ∨ (0 < F (e x) ∧ F (e y) < 0) by
    simpa only [F, Function.comp_apply, Homeomorph.symm_apply_apply] using h
  rcases lt_or_gt_of_ne hu0 with hNu | hPu
  · have huN : e u ∈ N := ⟨hNu, mem_univ _⟩
    have hxPos : 0 < F (e x) := by
      rcases same_strict_sign hN F hF.continuousOn hN0 _ _ huN hxN with hh | hh
      · exact hh.2
      · exact False.elim (hu'.not_gt hh.1)
    have hvP : e v ∈ P := by
      rcases lt_or_gt_of_ne hv0 with hNv | hPv
      · have hvN : e v ∈ N := ⟨hNv, mem_univ _⟩
        rcases same_strict_sign hN F hF.continuousOn hN0 _ _ huN hvN with hh | hh
        · exact False.elim (hv'.not_gt hh.2)
        · exact False.elim (hu'.not_gt hh.1)
      · exact ⟨hPv, mem_univ _⟩
    have hyNeg : F (e y) < 0 := by
      rcases same_strict_sign hP F hF.continuousOn hP0 _ _ hvP hyP with hh | hh
      · exact False.elim (hv'.not_gt hh.1)
      · exact hh.2
    exact Or.inr ⟨hxPos, hyNeg⟩
  · have huP : e u ∈ P := ⟨hPu, mem_univ _⟩
    have hyPos : 0 < F (e y) := by
      rcases same_strict_sign hP F hF.continuousOn hP0 _ _ huP hyP with hh | hh
      · exact hh.2
      · exact False.elim (hu'.not_gt hh.1)
    have hvN : e v ∈ N := by
      rcases lt_or_gt_of_ne hv0 with hNv | hPv
      · exact ⟨hNv, mem_univ _⟩
      · have hvP : e v ∈ P := ⟨hPv, mem_univ _⟩
        rcases same_strict_sign hP F hF.continuousOn hP0 _ _ huP hvP with hh | hh
        · exact False.elim (hv'.not_gt hh.2)
        · exact False.elim (hu'.not_gt hh.1)
    have hxNeg : F (e x) < 0 := by
      rcases same_strict_sign hN F hF.continuousOn hN0 _ _ hvN hxN with hh | hh
      · exact False.elim (hv'.not_gt hh.1)
      · exact hh.2
    exact Or.inl ⟨hxNeg, hyPos⟩

/-- A smooth signed crossing coordinate need only coincide locally with
the pulled-back native wall coordinate. -/
theorem exists_rendered_wall_crossing_germ
    (L : LiftedWall Γ cut) (e : ℍ ≃ₜ ℝ × ℝ)
    (hWall : ∀ z, (e z).1 = 0 ↔ z ∈ L.val)
    (H : ℍ ≃ₜ ℍ) (q : ℝ → ℍ) (t : ℝ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hFt : f t = 0)
    (hDerivative : deriv f t ≠ 0)
    (hAgree : (fun s => (e (H.symm (q s))).1) =ᶠ[𝓝 t] f) :
    ∃ S ∈ 𝓝 t, ∀ a ∈ S, a < t → ∀ b ∈ S, t < b →
      (wallValue Γ cut L (H.symm (q a)) < 0 ∧ 0 < wallValue Γ cut L (H.symm (q b))) ∨
      (0 < wallValue Γ cut L (H.symm (q a)) ∧ wallValue Γ cut L (H.symm (q b)) < 0) := by
  obtain ⟨S, hS, hCross⟩ := exists_signed_crossing_germ f hf t hFt hDerivative
  refine ⟨S ∩ {s | (e (H.symm (q s))).1 = f s}, inter_mem hS hAgree, ?_⟩
  intro a ha hat b hb htb
  rcases hCross a ha.1 hat b hb.1 htb with hc | hc
  · exact wallValue_opposite_of_opposite_coordinate Γ cut L e hWall
      (ha.2.trans_lt hc.1) (hc.2.trans_eq hb.2.symm)
  · rcases wallValue_opposite_of_opposite_coordinate Γ cut L e hWall
        (hb.2.trans_lt hc.2) (hc.1.trans_eq ha.2.symm) with hd | hd
    · exact Or.inr ⟨hd.2, hd.1⟩
    · exact Or.inl ⟨hd.2, hd.1⟩


end WP.Spectral.RelativeGeodesic

end


/-! Transverse crossings of a physical reference Fermi track give the
strict sign transition of the frozen wall before rendering. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Genuine Fermi coordinates in the specified SL frame on the entire
original upper half-plane. -/
def fermiFrameChart (frame : SL(2, ℝ)) : ℍ ≃ₜ ℝ × ℝ :=
  (Homeomorph.smul frame⁻¹).trans fermiChart

theorem fermiFrameChart_apply_fermiPoint (frame : SL(2, ℝ)) (r s : ℝ) :
    fermiFrameChart frame (frame • fermiPoint r s) = (r, s) := by
  change fermiCoordinates (frame⁻¹ • (frame • fermiPoint r s)) = _
  rw [inv_smul_smul, fermiCoordinates_point]

theorem fermiFrameChart_point_apply (frame : SL(2, ℝ)) (z : ℍ) :
    frame • fermiPoint (fermiFrameChart frame z).1 (fermiFrameChart frame z).2 = z := by
  apply (fermiFrameChart frame).injective
  rw [fermiFrameChart_apply_fermiPoint]

theorem fermiFrameChart_fst_eq_zero_iff (frame : SL(2, ℝ)) (z : ℍ) :
    (fermiFrameChart frame z).1 = 0 ↔ z ∈ range (fun s : ℝ => frame • fermiPoint 0 s) := by
  constructor
  · intro h
    refine ⟨(fermiFrameChart frame z).2, ?_⟩
    change frame • fermiPoint 0 (fermiFrameChart frame z).2 = z
    rw [← h, fermiFrameChart_point_apply]
  · rintro ⟨s, rfl⟩
    rw [fermiFrameChart_apply_fermiPoint]

/-- In a band around the chosen native axis, a literal final Fermi
translation supplies the exact signed crossing function of a rendered
wall in the original parameter. -/
theorem exists_fermiRail_wall_crossing_germ
    (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (L : LiftedWall Γ cut) (frame : SL(2, ℝ))
    (hAxis : L.val = range (fun s : ℝ => frame • fermiPoint 0 s))
    (H : ℍ ≃ₜ ℍ) {a b r₀ : ℝ} (hZero : 0 ∈ Ioo a b) (hR₀ : r₀ ∈ Ioo a b)
    (hTranslation : ∀ r s : ℝ, r ∈ Icc a b → r + r₀ ∈ Icc a b →
      H (frame • fermiPoint r s) = frame • fermiPoint (r + r₀) s)
    (q : ℝ → ℍ) (hq : Continuous q) (t : ℝ) (ht : q t ∈ H '' L.val)
    (hSmooth : ContDiff ℝ 1 (fun s : ℝ => (fermiFrameChart frame (q s)).1))
    (hDeriv : deriv (fun s : ℝ => (fermiFrameChart frame (q s)).1) t ≠ 0) :
    ∃ S ∈ 𝓝 t, ∀ u ∈ S, u < t → ∀ v ∈ S, t < v →
      (wallValue Γ cut L (H.symm (q u)) < 0 ∧ 0 < wallValue Γ cut L (H.symm (q v))) ∨
      (0 < wallValue Γ cut L (H.symm (q u)) ∧ wallValue Γ cut L (H.symm (q v)) < 0) := by
  let e := fermiFrameChart frame
  let r (u : ℝ) := (e (H.symm (q u))).1
  let R (u : ℝ) := (e (q u)).1
  have hWall (z : ℍ) : (e z).1 = 0 ↔ z ∈ L.val := by
    rw [hAxis]
    exact fermiFrameChart_fst_eq_zero_iff frame z
  have hT : r t = 0 := by
    obtain ⟨z, hz, he⟩ := ht
    change (e (H.symm (q t))).1 = 0
    rw [← he, H.symm_apply_apply]
    exact (hWall z).mpr hz
  have hFermi (z : ℍ) (hr : (e z).1 ∈ Icc a b) (hr' : (e z).1 + r₀ ∈ Icc a b) :
      (e (H z)).1 = (e z).1 + r₀ := by
    have h := hTranslation (e z).1 (e z).2 hr hr'
    rw [fermiFrameChart_point_apply] at h
    rw [h]
    exact congrArg Prod.fst (fermiFrameChart_apply_fermiPoint frame _ _)
  have hTR₀ : R t - r₀ = 0 := by
    have h1 : r t ∈ Icc a b := hT.symm ▸ Ioo_subset_Icc_self hZero
    have h2 : r t + r₀ ∈ Icc a b := by rw [hT, zero_add]; exact Ioo_subset_Icc_self hR₀
    have h := hFermi (H.symm (q t)) h1 h2
    rw [H.apply_symm_apply] at h
    change R t = r t + r₀ at h
    rw [h, hT, zero_add, sub_self]
  have hrCont : Continuous r := (e.continuous.comp (H.symm.continuous.comp hq)).fst
  have hNear : r =ᶠ[𝓝 t] (fun s => R s - r₀) := by
    have h1 : r t ∈ Ioo a b := hT.symm ▸ hZero
    have h2 : r t + r₀ ∈ Ioo a b := by rw [hT, zero_add]; exact hR₀
    have hrAdd : Continuous (fun u => r u + r₀) := hrCont.add continuous_const
    filter_upwards [hrCont.continuousAt (isOpen_Ioo.mem_nhds h1),
      hrAdd.continuousAt (isOpen_Ioo.mem_nhds h2)] with s hs hs'
    have h := hFermi (H.symm (q s)) (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs')
    rw [H.apply_symm_apply] at h
    change R s = r s + r₀ at h
    exact (eq_sub_of_add_eq h.symm)
  have hRDiff : DifferentiableAt ℝ R t :=
    (hSmooth.differentiable (by simp)).differentiableAt
  have hRDer : deriv (fun s => R s - r₀) t = deriv R t :=
    (hRDiff.hasDerivAt.sub_const r₀).deriv
  apply exists_rendered_wall_crossing_germ Γ cut L e hWall H q t (fun s => R s - r₀)
    (hSmooth.sub contDiff_const) hTR₀ _ hNear
  rwa [hRDer]


end WP.Spectral.RelativeGeodesic

end
