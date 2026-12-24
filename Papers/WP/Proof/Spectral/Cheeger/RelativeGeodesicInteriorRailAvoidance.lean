import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingElimination
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiParallelCompression

noncomputable section
set_option autoImplicit false

open Function Metric Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Topology.SimpleLoopPrimitive
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- If the central geodesic is interior and misses the protected curves,
an entire neighborhood of nearby rails is allowable. This supplies the
reference band and clears its selected regular rail by actual cut motions. -/
theorem exists_actual_cut_motion_avoiding_an_interior_fermi_rail {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ ≤ l.group)
    (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (hInterior : ∀ x, π (q x) ∈ interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hEssential : ∀ i, basedClass (placed i) ≠ 1)
    (hProtect : ∀ i, Disjoint (placed i).trace (range (π ∘ q))) :
    let frame := conjugator γ hγ
    let Rail (r : ℝ) := range (fun s : ℝ => π (frame • fermiPoint r s))
    Rail 0 ⊆ interior (imageDomain Γ C) →
    (∀ i, Disjoint (placed i).trace (Rail 0)) →
    ∃ (r : ℝ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) ∧
      Rail r ⊆ interior (imageDomain Γ C) ∧
      (∀ i, Disjoint (placed i).trace (Rail r)) ∧
      (∀ t, M.coverLift (1, q t) = p t) ∧ (∀ t, p (t + 1) = γ • p t) ∧
      (∀ i (t : unitInterval) x, π x ∈ (placed i).trace → M.coverLift (t, x) = x) ∧
      Disjoint (range (π ∘ p)) (Rail r) ∧ ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧
      (∀ t, deriv (fun s => (p s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ ∀ t, π (p t) ∈ interior (imageDomain Γ C) := by
  let frame := conjugator γ hγ
  let ell := translationLength (γ : SL(2, ℝ))
  let width := Real.arsinh (1 / Real.sinh (ell / 2))
  let Rail (r : ℝ) := range (fun s : ℝ => π (frame • fermiPoint r s))
  let U := interior (imageDomain Γ C) \ ⋃ i, (placed i).trace
  have hWidth : 0 < width :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr
      (half_pos (translationLength_pos γ hγ))))
  have hU : IsOpen U := isOpen_interior.sdiff
    (isClosed_iUnion_of_finite fun i => (isCompact_range (placed i).map.continuous).isClosed)
  dsimp only
  intro hCenter hCenterProtect
  let V : Set ℝ := {r | |r| < width ∧ ∀ s, actualFermiCylinder Γ γ hγ (r, s) ∈ U}
  have hV : IsOpen V := isOpen_actualFermiRadialSet Γ γ hγ width U hU
  have h0 : (0 : ℝ) ∈ V := by
    refine ⟨by simpa only [abs_zero] using hWidth, ?_⟩
    intro s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [actualFermiCylinder_apply]
    have ht : π (frame • fermiPoint 0 t) ∈ Rail 0 := mem_range_self t
    refine ⟨hCenter ht, ?_⟩
    intro ht'
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht'
    exact disjoint_left.mp (hCenterProtect i) hi ht
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hV 0 h0
  let δ := min (width / 4) ε
  have hδ : 0 < δ := lt_min (by positivity) hε
  have hd₁ : δ ≤ width / 4 := min_le_left _ _
  have hd₂ : δ ≤ ε := min_le_right _ _
  have hBand : Ioo (-δ) δ ⊆ Ioo (-width / 2) (width / 2) := by
    intro x hx
    exact ⟨by linarith only [hx.1, hd₁, hWidth], by linarith only [hx.2, hd₁, hWidth]⟩
  have hSafe (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : r ∈ V := by
    apply hBall
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr hr).trans_le hd₂
  have hAll (r : ℝ) (hr : r ∈ Ioo (-δ) δ) (s : ℝ) :
      π (frame • fermiPoint r s) ∈ U := by
    have he := (hSafe r hr).2 (s : AddCircle ell)
    rw [actualFermiCylinder_apply] at he
    exact he
  have hRailInterior (r : ℝ) (hr : r ∈ Ioo (-δ) δ) : Rail r ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s, rfl⟩
    exact (hAll r hr s).1
  have hRailProtect (r : ℝ) (hr : r ∈ Ioo (-δ) δ) (i : ι) :
      Disjoint (placed i).trace (Rail r) := by
    apply disjoint_left.mpr
    rintro _ hi ⟨s, rfl⟩
    exact (hAll r hr s).2 (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨r, M, p, hr, hMotion⟩ :=
    exists_actual_cut_motion_avoiding_a_regular_fermi_rail Δ F z hz P l hΔ q γ hDeck hγ
      hq hReg hSimple hInterior placed hEssential hProtect width (-width / 2) (width / 2) (-δ) δ
      (by linarith only [hWidth]) ⟨by linarith only [hWidth], by linarith only [hWidth]⟩
      (by linarith only [hWidth]) le_rfl (by linarith only [hδ]) hBand
      (fun r hr s => (hAll r hr s).1) hRailProtect
  exact ⟨r, M, p, (hSafe r hr).1, hRailInterior r hr, hRailProtect r hr, hMotion⟩

end WP.Spectral.RelativeGeodesic
