import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReturnKind

/-! Disintegrate each measured return orbit over the two true geodesic lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

variable (hr : 1 < pantsDimension S.g S.n) {L : List ℝ} (B : BoundaryList S i L)

theorem returnMass_finite (v : returnOrbits hS hd i σ) :
    returnMass hS hd i σ v ≠ ⊤ := by
  have hf := actualWPModuliMeasure_finite S.g S.n S.L S.hs S.hp
  rw [actualWP_orbit_partition hS hd i σ] at hf
  apply ne_top_of_le_ne_top _ (ENNReal.le_tsum v)
  intro h
  exact (ENNReal.add_ne_top.mp hf).2 (ENNReal.mul_eq_top.mpr (Or.inl ⟨by norm_num,h⟩))

theorem placed_return (e : (C₀).Bend) (K : NeckCut S 2 ((C₀).bendCode e)) :
    Nonempty (Placement S quadrant (kindData S.g L (cutKind hS hd i σ B e K))
      ((C₀).bendCode e) id) := by
  obtain ⟨U,he,hu⟩ := match_return hS hd i σ B (Stock.compares S) e K
  obtain ⟨V,P,hp,hh⟩ := return_compare hS hd i σ B e U hu
  rw [← he]
  have ha := bend_root hS hd i σ e V
  have hv := based_at V ha (Or.inr (by decide)) (by decide)
  exact ReturnSlices.placement ⟨V,P,hp,hh.piecewise hv ha⟩

theorem return_word_integral (v : returnOrbits hS hd i σ) (q : ℝ × ℝ → ℝ≥0∞)
    (hq : Measurable q) :
    AEMeasurable (fun z => q z * (kindData S.g L (returnKind hS hd i σ hr B v) z).content)
      quadrant ∧
    wordMass (seedWord v) q =
      ∫⁻ z, q z * (kindData S.g L (returnKind hS hd i σ hr B v) z).content ∂quadrant := by
  let e := (seedWord_mem v).choose
  have he : (C₀).bendCode e = seedWord v := (seedWord_mem v).choose_spec
  obtain ⟨A⟩ := placed_return hS hd i σ B e (bend_cut hS hd i σ hr e).some
  rw [← he]
  exact (A.cut measurable_id (bend_actual hS hd i σ _ (Set.mem_range_self e))).transport q hq _
    (word_subgroup_weight _).choose_spec.1 (word_subgroup_weight _).choose_spec.2

def insideDensity (g : ℕ) (x : ℝ) (L : List ℝ) (k : Kind g L) (z : ℝ × ℝ) :=
  ENNReal.ofReal (fourMarkedNormalizedGap x 0 (total z)) * (kindData g L k z).content

theorem returnMass_integral (v : returnOrbits hS hd i σ) :
    AEMeasurable (insideDensity S.g (S.L i) L (returnKind hS hd i σ hr B v)) quadrant ∧
    returnMass hS hd i σ v =
      ∫⁻ z, insideDensity S.g (S.L i) L (returnKind hS hd i σ hr B v) z ∂quadrant :=
  return_word_integral hS hd i σ hr B v _
    ((fourMarkedNormalizedGap_measurable _ _).comp
      (measurable_fst.add measurable_snd)).ennreal_ofReal

theorem returnMass_real (v : returnOrbits hS hd i σ) :
    (returnMass hS hd i σ v).toReal =
      ∫ t, ∫ s, (insideDensity S.g (S.L i) L (returnKind hS hd i σ hr B v) (t,s)).toReal
        ∂Leading.ray ∂Leading.ray := by
  obtain ⟨hm,he⟩ := returnMass_integral hS hd i σ hr B v
  have hf := returnMass_finite hS hd i σ v
  rw [he] at hf
  rw [he,← integral_toReal hm (ae_lt_top' hm hf)]
  exact integral_prod _ (integrable_toReal_of_lintegral_ne_top hm hf)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
