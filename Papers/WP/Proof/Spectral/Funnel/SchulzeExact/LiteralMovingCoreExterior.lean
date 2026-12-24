import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedWallSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingInwardSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOneFunnelAnnuli
import Papers.WP.Proof.Spectral.Hecke.Group.FunnelAxisSemicircle

/-! The physical exterior of the moving marked source is a union of
strict original semicircle inequalities indexed by fixed deck words. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelCuffProof
open WP.V5.Spectral.HeckeIndexTwoProof
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification Axial.Uniqueness
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.FermiCollar

/-- A signed continuous function of the original physical lift, whose
negative set is the open marked exterior half-plane at positive waist. -/
def literalMarkedCircleGap (s : ℝ≥0) (z : ℍ) : ℝ :=
  let w := 2*Real.cosh ((s : ℝ)/4)
  (z.re-w/2)^2+z.im^2-(w^2/4-1)

private theorem continuous_literalMarkedCircleGap :
    Continuous (fun p : ℝ≥0 × ℍ => literalMarkedCircleGap p.1 p.2) := by
  unfold literalMarkedCircleGap
  fun_prop

/-- The literal moving exterior is open, since an individual strict
actual deck half-plane is an open witness at every exterior lift. -/
def literalMovingExterior : Set (ℝ≥0 × ℍ) :=
  ⋃ g : FreeGroup Bool, {p | literalMarkedCircleGap p.1 (wordMatrix (p.1 : ℝ) g • p.2) < 0}

theorem isOpen_literalMovingExterior : IsOpen literalMovingExterior := by
  apply isOpen_iUnion
  intro g
  have hMove : Continuous (fun p : ℝ≥0 × ℍ => wordMatrix (p.1 : ℝ) g • p.2) :=
    ((wordMatrix_continuous g).comp (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
  exact isOpen_lt (continuous_literalMarkedCircleGap.comp (continuous_fst.prodMk hMove)) continuous_const

/-- An endpoint lift never lies in a moving positive-width exterior. -/
theorem notMem_literalMovingExterior_zero (z : ℍ) : (0,z) ∉ literalMovingExterior := by
  intro h
  obtain ⟨g,hg⟩ := mem_iUnion.mp h
  let x := wordMatrix 0 g • z
  change literalMarkedCircleGap 0 x < 0 at hg
  norm_num [literalMarkedCircleGap] at hg
  nlinarith only [hg,sq_nonneg (x.re-1),sq_nonneg x.im]

private theorem literal_marked_circleGap_zero_iff (s : ℝ≥0) (hs : 0 < (s : ℝ))
    (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s) (a t : ℝ) :
    literalMarkedCircleGap s (literalPositivePinchingPoint s hs a t) = 0 ↔ a = 0 := by
  let w := 2*Real.cosh ((s : ℝ)/4)
  let z := literalPositivePinchingPoint s hs a t
  have hw : 2 < w := source_waist_parameter_gt_two s hs
  have hGap : literalMarkedCircleGap s z = 0 ↔ (z.re-w/2)^2+z.im^2 = w^2/4-1 := sub_eq_zero
  have hAxis : (z.re-w/2)^2+z.im^2 = w^2/4-1 ↔ z ∈ range (hyperbolicAxis (literalPinchingMarkedWord s) hA) := by
    let A := literalPinchingMarkedWord s
    let m : PSL2 := QuotientGroup.mk A
    have hAx := axisSet_eq_range m (hyperbolicAxis A hA) (isometry_hyperbolicAxis A hA)
      (translationLength A) (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
    rw [← hAx]
    change _ ↔ z ∈ axisSet (QuotientGroup.mk (parabolicA w * parabolicB w) : PSL2)
    rw [actual_AB_axis_semicircle w hw]
    rfl
  rw [hGap,hAxis,← original_positive_marked_stable_frame_axis s hs hA hLen,
    frame_axis_iff]
  let P := literalPositivePinchingFermiFrame s hs
  change (P⁻¹ • (P • fermiPoint (Real.arsinh (a/(s : ℝ))) ((s : ℝ)*t))).re = 0 ↔ _
  rw [inv_smul_smul]
  change Real.exp ((s : ℝ)*t)*Real.sinh (Real.arsinh (a/(s : ℝ)))/
    Real.cosh (Real.arsinh (a/(s : ℝ))) = 0 ↔ _
  rw [Real.sinh_arsinh,div_eq_zero_iff,mul_eq_zero,div_eq_zero_iff]
  simp only [(Real.exp_pos ((s : ℝ)*t)).ne',hs.ne',false_or,or_false,(Real.cosh_pos _).ne']

/-- The strict original circle inequality is exactly the actual
exterior for the marked wall, including the literal side choice. -/
theorem literal_marked_circleGap_neg_iff_wallOutside
    (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant (sourceGroup s) C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s) hA) = i.val) (z : ℍ) :
    literalMarkedCircleGap s z < 0 ↔ z ∈ wallOutside C o ho i := by
  obtain ⟨⟨a,t⟩,rfl⟩ := surjective_literal_positive_pinching_cell s hs z
  let z := literalPositivePinchingPoint s hs a t
  change literalMarkedCircleGap s z < 0 ↔ z ∈ wallOutside C o ho i
  have hParabolic : parabolicA (2*Real.cosh ((s : ℝ)/4)) ∈ sourceGroup s := by
    change parabolicA _ ∈ twoParabolicSLGroup _
    exact Subgroup.subset_closure (by simp)
  have hSide := original_positive_marked_wall_side_of_parabolic s hs hA hLen (sourceGroup s)
    C hconv hInv o ho i hAxis hParabolic (literal_positive_pinching_point_outside_axis_iff s hs) a t
  have hPos : 0 < literalMarkedCircleGap s z ↔ 0 < a :=
    sub_pos.trans (literal_positive_pinching_point_outside_axis_iff s hs a t)
  have hZero := literal_marked_circleGap_zero_iff s hs hA hLen a t
  rw [hSide]
  constructor
  · intro h
    refine lt_of_le_of_ne (le_of_not_gt (fun ha => h.not_gt (hPos.mpr ha))) ?_
    intro hEq
    exact h.ne (hZero.mpr hEq)
  · intro h
    refine lt_of_le_of_ne (le_of_not_gt (fun hp => h.not_gt (hPos.mp hp))) ?_
    intro hEq
    exact h.ne (hZero.mp hEq)

/-- Every original exterior point is in a deck translate of the
actual unique marked half-plane. -/
theorem mem_literalMovingExterior_of_actual_core_compl
    (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant (sourceGroup s) C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s) hA) = i.val)
    (hOne : Nat.card (ConnectedComponents (boundary (sourceGroup s) C)) = 1) (z : ℍ) :
    (s,z) ∈ literalMovingExterior ↔ z ∉ C := by
  let Γ := sourceGroup s
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
  let q := OrbitSurface.projection Γ
  have hWall (x : ℍ) := literal_marked_circleGap_neg_iff_wallOutside s hs hA hLen
    C hconv hInv o ho i hAxis x
  constructor
  · intro h hz
    obtain ⟨g,hg⟩ := mem_iUnion.mp h
    let x := wordMatrix (s : ℝ) g • z
    have hOut : x ∈ wallOutside C o ho i := (hWall x).mp hg
    have hx : x ∈ C := hInv (originalWordEquiv s g) z hz
    have hInside := wall_inside_nonneg C hconv o ho i x hx
    exact (not_lt_of_ge hInside) hOut
  · intro hz
    have hZ : q z ∉ imageDomain Γ C := by
      intro h
      apply hz
      rw [← preimage_imageDomain Γ C hInv]
      exact h
    have h := image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i
    obtain ⟨x,hx,hxz⟩ : q z ∈ q '' wallOutside C o ho i := h.symm ▸ hZ
    obtain ⟨γ,hg⟩ := (OrbitSurface.projection_eq_iff Γ z x).mp hxz.symm
    obtain ⟨g,rfl⟩ := (originalWordEquiv s).surjective γ
    apply mem_iUnion.mpr
    exact ⟨g,(hWall _).mpr (hg.symm ▸ hx)⟩

end WP.V5.Spectral.SchulzeExact
