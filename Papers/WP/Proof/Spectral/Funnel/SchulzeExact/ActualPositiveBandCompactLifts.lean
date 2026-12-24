import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedWallSide

/-! Positive standard waist bands have a common compact set of actual
period representatives as the original waist varies away from zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWaistBorel
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The original signed Fermi period points vary continuously throughout
the positive waist family, on both sides of the actual axis. -/
theorem continuous_actual_positive_pinching_points {T : Type*} [TopologicalSpace T]
    (s : T → ℝ) (hs : ∀ t, 0 < s t) (hS : Continuous s) :
    Continuous (fun p : T × ℝ × ℝ =>
      literalPositivePinchingPoint (s p.1) (hs p.1) p.2.1 p.2.2) := by
  let X := T × ℝ × ℝ
  let d (p : X) := 2 * Real.sinh (s p.1 / 2)
  let A (p : X) := Real.arsinh (p.2.1 / s p.1)
  let B (p : X) := s p.1 * p.2.2
  let P (p : X) := literalPinchingWorldFrame (s p.1)
  let Y (p : X) := fermiPoint (A p) (B p)
  have hdPos (p : X) : 0 < d p :=
    mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (half_pos (hs p.1)))
  have hFst : Continuous (Prod.fst : X → T) := continuous_fst
  have hS' : Continuous (fun p : X => s p.1) := hS.comp hFst
  have hd : Continuous d := (Real.continuous_sinh.comp (hS'.div_const 2)).const_mul 2
  have hA : Continuous A := Real.continuous_arsinh.comp
    ((continuous_fst.comp continuous_snd).div hS' (fun p => (hs p.1).ne'))
  have hB : Continuous B := hS'.mul (continuous_snd.comp continuous_snd)
  have hYreal : Continuous (fun p : X => (Y p : ℂ)) := by
    change Continuous (fun p => Complex.mk (Real.exp (B p) * Real.sinh (A p) / Real.cosh (A p))
      (Real.exp (B p) / Real.cosh (A p)))
    have hc : ∀ p, Real.cosh (A p) ≠ 0 := fun p => (Real.cosh_pos _).ne'
    have hC := Real.continuous_cosh.comp hA
    have hSinh := Real.continuous_sinh.comp hA
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hB.rexp.mul hSinh).div hC hc).prodMk (hB.rexp.div hC hc))
  have hZ : Continuous (fun p : X => pinchingFermiAffineFrame (d p) (hdPos p) • Y p) := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff.mpr
    change Continuous (fun p : X => ((pinchingFermiAffineFrame (d p) (hdPos p) • Y p : ℍ) : ℂ))
    have h := (hYreal.sub (continuous_const (y := (1 : ℂ)))).div (Complex.continuous_ofReal.comp hd)
      (fun p => Complex.ofReal_ne_zero.mpr (hdPos p).ne')
    exact h.congr (fun p => (pinching_fermi_affine_frame_action (d p) (hdPos p) (Y p)).symm)
  have hP : Continuous P := continuous_literal_pinching_world_frame.comp hS'
  have h : Continuous (fun p : X => P p • (pinchingFermiAffineFrame (d p) (hdPos p) • Y p)) :=
    hP.smul hZ
  exact h.congr (fun p => (mul_smul (literalPinchingWorldFrame (s p.1))
    (pinchingFermiAffineFrame (d p) (hdPos p)) (Y p)).symm)

/-- The original signed physical coordinate is the period times the
hyperbolic sine of the distance to its axis, in absolute value. -/
theorem literal_positive_pinching_point_axis_distance_sinh
    (s : ℝ) (hs : 0 < s) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s) (a t : ℝ) :
    s * Real.sinh (infDist (literalPositivePinchingPoint s hs a t)
      (range (hyperbolicAxis (literalPinchingMarkedWord s) hA))) = |a| := by
  rw [infDist_hyperbolicAxis,Real.sinh_arsinh]
  have h := original_positive_marked_stable_area_abs s hs hA hLen s (abs_of_pos hs) a t
  simpa only [abs_mul,abs_of_pos hs] using h

/-- Closed standard bands of fixed hyperbolic radius admit common
compact original lifts on every compact positive waist window. -/
theorem exists_compact_literal_positive_waist_band_lifts
    (T : Set ℝ≥0) (hT : IsCompact T) (hPos : ∀ s : T, 0 < s.val.val)
    (S R : ℝ) (hS : ∀ s : T, s.val.val ≤ S) (hR : 0 ≤ R)
    (hA : ∀ s : T, 2 < |Matrix.trace (literalPinchingMarkedWord s.val.val).val|)
    (hLen : ∀ s : T, translationLength (literalPinchingMarkedWord s.val.val) = s.val.val) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ (s : T) (x : ℍ),
      infDist x (range (hyperbolicAxis (literalPinchingMarkedWord s.val.val) (hA s))) ≤ R →
      OrbitSurface.projection (sourceGroup s.val) x ∈
        OrbitSurface.projection (sourceGroup s.val) '' K := by
  let C := S * Real.sinh R
  let p (q : T × ℝ × ℝ) := literalPositivePinchingPoint q.1.val.val (hPos q.1) q.2.1 q.2.2
  let K := p '' (univ ×ˢ (Icc (-C) C ×ˢ Icc 0 1))
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have hp : Continuous p := continuous_actual_positive_pinching_points (fun s : T => s.val.val) hPos
    (NNReal.continuous_coe.comp continuous_subtype_val)
  refine ⟨K,(isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image hp,?_⟩
  intro s x hx
  obtain ⟨⟨a,t⟩,rfl⟩ := surjective_literal_positive_pinching_cell s.val.val (hPos s) x
  have hSBound : |a| ≤ C := by
    rw [← literal_positive_pinching_point_axis_distance_sinh s.val.val (hPos s) (hA s) (hLen s) a t]
    exact (mul_le_mul_of_nonneg_left ((Real.sinh_le_sinh).mpr hx) (hPos s).le).trans
      (mul_le_mul_of_nonneg_right (hS s) (Real.sinh_nonneg_iff.mpr hR))
  let n := -⌊t⌋
  let y := literalPositivePinchingPoint s.val.val (hPos s) a (t + (n : ℝ))
  have hy : y ∈ K := by
    refine ⟨(s,a,t + (n : ℝ)),⟨mem_univ _, abs_le.mp hSBound,?_⟩,rfl⟩
    constructor
    · dsimp [n]
      push_cast
      linarith [Int.floor_le t]
    · dsimp [n]
      push_cast
      linarith [Int.lt_floor_add_one t]
  let γ := originalWordEquiv s.val (markedUnitBlock true)
  let g : sourceGroup s.val := γ⁻¹ ^ n
  have hγ : (γ : SL(2, ℝ)) = literalPinchingMarkedWord s.val.val :=
    original_marked_pinching_word_readout s.val
  let x := literalPositivePinchingPoint s.val.val (hPos s) a t
  have hg : g • x = y := by
    change ((g : sourceGroup s.val) : SL(2, ℝ)) • x = y
    simp only [g,Subgroup.coe_zpow,Subgroup.coe_inv,hγ]
    exact literal_positive_pinching_deck_zpow s.val.val (hPos s) a t n
  refine ⟨y,hy,?_⟩
  rw [← hg]
  exact OrbitSurface.projection_smul (sourceGroup s.val) g x

end WP.V5.Spectral.SchulzeExact
