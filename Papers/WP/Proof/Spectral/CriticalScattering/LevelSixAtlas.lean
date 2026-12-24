import Papers.WP.Proof.Spectral.CriticalScattering.LevelSixLift
import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas

/-! The original arithmetic example and its complete width-one atlas
use a single explicit coherent cover and the same hyperbolic area. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.CriticalScattering
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel

local notation "SixSurface" => levelSixCofiniteSurfaceGroup.val
local notation "SixLift" => levelSixCoherentLift
local notation "LiftedDeck" => levelSixCoherentLift.group
local instance : DiscreteTopology LiftedDeck := lift_discrete (Deck SixSurface) SixLift
local instance : IsCancelSMul LiftedDeck ℍ := by
  let : IsCancelSMul (Deck SixSurface) ℍ := native_free_of_torsionFree (Deck SixSurface) (SixSurface).property.2
  exact lift_free (Deck SixSurface) SixLift

/-- The literal coherent level-six quotient has the same physical area as
the genuine cofinite projective quotient. -/
theorem levelSix_lift_area_finite : OrbitSurface.area LiftedDeck univ ≠ ⊤ := by
  have h := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving SixSurface SixLift).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h]
  exact levelSixCofiniteSurfaceGroup.property.2

/-- All actual level-six cusp charts and the compact complement are
constructed on the same coherent lift used in the determinant endpoint. -/
def levelSixCuspAtlas : Cusps.CuspAtlas LiftedDeck :=
  Cusps.canonicalCuspAtlas LiftedDeck levelSix_lift_area_finite

open WP.Geometry.HyperbolicCusps

/-- The constructed atlas has an actual cusp. The nonidentity arithmetic
parabolic supplies a primitive class in the very same coherent lift. -/
theorem levelSixCuspAtlas_count_pos : 0 < levelSixCuspAtlas.count := by
  obtain ⟨A,hA,hTrace,hProjective⟩ := levelSix_has_unit_parabolic
  let B := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A
  let b : Deck SixSurface := ⟨QuotientGroup.mk B,Subgroup.mem_map.mpr ⟨A,hA,rfl⟩⟩
  let a := (SixLift).equivalence.symm b
  have ha : (QuotientGroup.mk a.val : PSL2) = QuotientGroup.mk B := by
    rw [(SixLift).projects,(SixLift).equivalence.apply_symm_apply]
  have haNe : a ≠ 1 := by
    intro h
    apply hProjective
    change (QuotientGroup.mk B : PSL2) = 1
    rw [← ha,h]
    exact (QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))).map_one
  have hBTrace : Matrix.trace B.val = 2 := by
    rw [Matrix.trace_fin_two] at hTrace ⊢
    change ((A 0 0 : ℤ) : ℝ) + ((A 1 1 : ℤ) : ℝ) = 2
    exact_mod_cast hTrace
  have haTrace : |Matrix.trace a.val.val| = 2 := by
    rcases WP.V5.Spectral.ActualCuspCountProof.sl_mk_eq_sign a.val B ha with he | he
    · rw [he,hBTrace,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    · rw [he]
      change |Matrix.trace (-B.val)| = 2
      rw [Matrix.trace_neg,abs_neg,hBTrace,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨_,d,_,_,_,_,_,_,hTraceD,hPrim,hPower,_⟩ :=
      exists_actual_parabolic_cusp_frame LiftedDeck a haNe haTrace
  have hdNe : d ≠ 1 := by
    intro he
    exact haNe (by simpa only [he,one_pow] using hPower)
  have : Nonempty (ParabolicCuspClass LiftedDeck) :=
    ⟨Quotient.mk _ ⟨d,hdNe,hTraceD,hPrim⟩⟩
  have : Finite (ParabolicCuspClass LiftedDeck) :=
    finite_parabolicCuspClass LiftedDeck levelSix_lift_area_finite
  rw [levelSixCuspAtlas,Cusps.canonicalCuspAtlas_count]
  exact Nat.card_pos

end WP.V5.Spectral.CriticalScattering
