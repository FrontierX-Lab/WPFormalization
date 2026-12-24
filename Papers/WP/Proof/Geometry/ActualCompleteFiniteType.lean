import Papers.WP.Proof.Geometry.ActualCoreStandardPair
import Papers.WP.Proof.Geometry.ActualCoreSingularEulerArea
import Papers.WP.Proof.Geometry.CompactConvexRestrictedArea
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface

/-! The original complete finite-area surface has a genuine standard finite-type homeomorphism. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Topology

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

/-- Genuine standard compact model with its proved free boundary removed. -/
def finiteTypeModel (g n : ℕ) : TopCat.{0} :=
  TopCat.of ((StandardOrientable.boundary g n)ᶜ : Set (StandardOrientable.model g n))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The entire ambient core interior is exactly the complement of the same physical frontier. -/
def coreInteriorComplementHomeomorph (δ : ℝ) :
    interior (deepParabolicTruncation Γ δ) ≃ₜ ↥((coreBoundary Γ δ)ᶜ) where
  toFun x := ⟨⟨x.val, interior_subset x.property⟩,
    (mem_interior_iff_notMem_frontier (interior_subset x.property)).mp x.property⟩
  invFun x := ⟨x.val.val,
    (mem_interior_iff_notMem_frontier x.val.property).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual push-in, actual core-complement identification and actual pair restriction. -/
def CorePairData.finiteTypeHomeomorph (D : CorePairData Γ) :
    OrbitSurface Γ ≃ₜ finiteTypeModel D.genus (cuspNumber Γ) :=
  D.pushIn.trans ((coreInteriorComplementHomeomorph Γ D.depth).trans
    (D.pair.homeomorph.subtype (fun x => not_congr (D.pair.mem_boundary_iff x))))

variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- Original surface to the true standard model, with geometric genus and actual cusps. -/
def finiteTypeHomeomorph :
    OrbitSurface Γ ≃ₜ finiteTypeModel (geometricGenus Γ hf) (cuspNumber Γ) :=
  (corePairData Γ hf).finiteTypeHomeomorph Γ

/-- The original integer singular Euler transports along the actual same-depth core equivalence. -/
theorem core_pair_euler (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) {g b : ℕ}
    (P : StandardOrientable.PairModel (deepParabolicTruncation Γ δ) (coreBoundary Γ δ) g b) :
    RationalActualCoreEuler.orbitEuler Γ hf = (2 : ℤ) - 2 * (g : ℤ) - (b : ℤ) := by
  change (Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 1) +
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 2) = _
  rw [RationalActualCoreEuler.finrank_coreHomologyIso Γ hf δ hδ hsmall 0,
    RationalActualCoreEuler.finrank_coreHomologyIso Γ hf δ hδ hsmall 1,
    RationalActualCoreEuler.finrank_coreHomologyIso Γ hf δ hδ hsmall 2]
  exact P.singular_euler

/-- Every actual core configuration has the same genuine original singular Euler. -/
theorem CorePairData.euler (D : CorePairData Γ) :
    RationalActualCoreEuler.orbitEuler Γ hf =
      (2 : ℤ) - 2 * (D.genus : ℤ) - (cuspNumber Γ : ℤ) :=
  core_pair_euler Γ hf D.depth D.positive (D.small.trans (by norm_num)) D.pair

theorem geometric_euler : RationalActualCoreEuler.orbitEuler Γ hf =
    (2 : ℤ) - 2 * (geometricGenus Γ hf : ℤ) - (cuspNumber Γ : ℤ) :=
  (corePairData Γ hf).euler Γ hf

include hf in
/-- All internally constructed data and depth choices yield the same geometric genus. -/
theorem core_data_genus_unique (D E : CorePairData Γ) : D.genus = E.genus := by
  have hd := D.euler Γ hf
  have he := E.euler Γ hf
  omega

/-- Any standard pair for any admissible-depth core has the same two genuine parameters. -/
theorem core_pair_parameters_unique (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)
    {g b : ℕ}
    (P : StandardOrientable.PairModel (deepParabolicTruncation Γ δ) (coreBoundary Γ δ) g b) :
    g = geometricGenus Γ hf ∧ b = cuspNumber Γ := by
  have hb : b = cuspNumber Γ := P.boundary_components_card.symm.trans
    (core_boundary_count Γ hf δ hδ hsmall)
  have hp := core_pair_euler Γ hf δ hδ hsmall P
  have hg := geometric_euler Γ hf
  constructor <;> omega

/-- Positivity is the original quotient area, proved on a genuine open fundamental region. -/
theorem actual_area_positive : 0 < OrbitSurface.area Γ univ := by
  have h := ConvexDomain.canonicalArea_pos Γ univ UpperHalfPlane.I
    (ConvexDomain.univInvariant Γ) isClosed_univ (by simp)
  rwa [ConvexDomain.canonicalArea_univ Γ univ (ConvexDomain.univInvariant Γ) isClosed_univ,
    ConvexDomain.imageDomain_univ] at h

/-- Strict negativity uses B-free area/Euler and real positive actual area. -/
theorem actual_euler_negative : RationalActualCoreEuler.orbitEuler Γ hf < 0 := by
  have hp : 0 < -2 * Real.pi * (RationalActualCoreEuler.orbitEuler Γ hf : ℝ) := by
    apply ENNReal.ofReal_pos.mp
    rw [← RationalActualCoreEuler.area_euler Γ hf]
    exact actual_area_positive Γ
  have hn : (RationalActualCoreEuler.orbitEuler Γ hf : ℝ) < 0 := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (show -2 * Real.pi ≤ 0 by linarith [Real.pi_pos]) h
    exact hp.not_ge hh
  exact_mod_cast hn

theorem geometric_stability : 2 < 2 * geometricGenus Γ hf + cuspNumber Γ := by
  have he := geometric_euler Γ hf
  have hn := actual_euler_negative Γ hf
  omega

/-- The natural interface value is exact by stability; it does not define integer χ or genus. -/
def negativeEuler : ℕ := 2 * geometricGenus Γ hf + cuspNumber Γ - 2

theorem negativeEuler_pos : 0 < negativeEuler Γ hf := by
  have h := geometric_stability Γ hf
  unfold negativeEuler
  omega

theorem negativeEuler_eq :
    negativeEuler Γ hf + 2 = 2 * geometricGenus Γ hf + cuspNumber Γ := by
  have h := geometric_stability Γ hf
  unfold negativeEuler
  omega

theorem negativeEuler_int : (negativeEuler Γ hf : ℤ) =
    -RationalActualCoreEuler.orbitEuler Γ hf := by
  have hs := geometric_stability Γ hf
  have he := geometric_euler Γ hf
  unfold negativeEuler
  rw [Nat.cast_sub (by omega : 2 ≤ 2 * geometricGenus Γ hf + cuspNumber Γ)]
  push_cast
  rw [he]
  ring

theorem geometric_gauss_bonnet : OrbitSurface.area Γ univ =
    ENNReal.ofReal (2 * Real.pi * (negativeEuler Γ hf : ℝ)) := by
  rw [RationalActualCoreEuler.area_euler Γ hf]
  apply congrArg ENNReal.ofReal
  have h : (negativeEuler Γ hf : ℝ) =
      -(RationalActualCoreEuler.orbitEuler Γ hf : ℝ) := by
    exact_mod_cast negativeEuler_int Γ hf
  rw [h]
  ring

end WP.Geometry.HyperbolicModel.CompleteFiniteType
