import Papers.WP.Proof.Local.AnnularSecondMoment.MixedPhysicalWindow
import Papers.WP.Proof.Local.AnnularSecondMoment.OriginalNonleading

/-! W.4(ii) on the physical nonleading mixed pairs with an exterior
waist. The actual original WP law and both original rooted weights
are retained throughout the uniform bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.RawFibre
open WP.V5.Stage1.CoherentLift WP.V5.Local.AnnularVariance WP.V5.AnnularMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

variable {g n : ℕ} (hs : WP.Stable g n)

/-- The actual mixed pair sum on an original WP surface, before passing
to any marked moduli or gluing parameter. -/
def originalPhysicalExteriorNonleadingSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  physicalExteriorNonleadingSum B (hcA g n X) (SB.regularity g n hs X) l
    (sourceCuspEquiv W0 g n hs X) (FinitePrimitive.originalSupportingPieces B (hcA g n X) l)
    R L j f q

include T S0 in
/-- The actual physical remainder admits a measurable majorant with a
uniform linear WP expectation. The majorant is the original finite-rank
marked-window sum. -/
theorem original_physical_exterior_nonleading_pair_majorant
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : ℝ → ℝ≥0∞), Measurable q →
        ∀ K J : ℝ, 0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, q t ≤ ENNReal.ofReal J) →
        ∃ Z : G.Moduli (gs m) (ns m) (fun _ => 0) → ℝ≥0∞, Measurable Z ∧
          (∀ X, originalPhysicalExteriorNonleadingSum A hcA W0 (hst m) R L j
            (fun a => ENNReal.ofReal (extendWindowTest f.val a)) q X ≤ Z X) ∧
          (∫⁻ X, Z X ∂wpProbability G (gs m) (ns m)) ≤ ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by

  let M := WP.V5.NativeRootBudget.rootCap R j
  let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
  have hW : 0 ≤ W := le_max_of_le_left (by positivity)
  let I := Fin (M+4)
  have hRank (r : I) := original_mixed_exterior_rank_mean_linear_bound A T hcA W0 S0
    r.val M W R hW hR j hj gs ns hst hg lam hlam hd
  choose C hC hBounds using hRank
  have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun r _ => hBounds r)
  refine ⟨∑ r : I,C r,Finset.sum_nonneg (fun r _ => hC r),?_⟩
  filter_upwards [hAll] with m hm
  intro f q hq K J hK hJ hf hqJ
  let fN := fun a => ENNReal.ofReal (extendWindowTest f.val a)
  have hfN : Measurable fN := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  let μ := wpProbability G (gs m) (ns m)
  let Z (r : I) := originalMixedExteriorRankSum A hcA W0 (hst m) r.val M W R j fN q
  have hZ (r : I) := hm r (mem_univ _) f q hq K J hK hJ hf hqJ
  refine ⟨fun X => ∑ r : I,Z r X, Finset.measurable_sum _ (fun r _ => (hZ r).1), ?_, ?_⟩
  · intro X
    let B := A.model (gs m) (ns m) X
    let l := chosenSourceLift B.surface
    exact physical_exterior_nonleading_sum_le_windows B (hcA (gs m) (ns m) X)
      (SB.regularity (gs m) (ns m) (hst m) X) l (sourceCuspEquiv W0 _ _ (hst m) X)
      (FinitePrimitive.originalSupportingPieces B (hcA (gs m) (ns m) X) l) R L hR j fN hfN q
  calc
    _ = ∑ r : I,∫⁻ X,Z r X ∂μ := lintegral_finsetSum _ (fun r _ => (hZ r).1)
    _ ≤ ∑ r : I,ENNReal.ofReal (C r*K*J*(gs m : ℝ)) :=
      Finset.sum_le_sum (fun r _ => (hZ r).2)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hC r) hK) hJ) (Nat.cast_nonneg _))]
      congr 1
      simp only [Finset.sum_mul]

include T S0 in
/-- The physical exterior-waist/nonannular mixed nonleading pair weight
has the claimed linear bound on the original WP family. The constant
precedes both Borel tests and their two independent bounds. -/
theorem original_physical_exterior_nonleading_pair_wp_mean
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : ℝ → ℝ≥0∞), Measurable q →
        ∀ K J : ℝ, 0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, q t ≤ ENNReal.ofReal J) →
        (∫⁻ X, originalPhysicalExteriorNonleadingSum A hcA W0 (hst m) R L j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a)) q X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨C,hC,hMajorant⟩ := original_physical_exterior_nonleading_pair_majorant A T hcA W0 S0
    R L hR j hj gs ns hst hg lam hlam hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hMajorant] with m hm
  intro f q hq K J hK hJ hf hqJ
  obtain ⟨Z,_,hPoint,hMean⟩ := hm f q hq K J hK hJ hf hqJ
  exact (lintegral_mono hPoint).trans hMean

include T S0 in
/-- Insert the genuine cyclic fibre of the original second root in the
mixed nonleading rate. Its own independent Borel test norm has the
paper's uniform bound. -/
theorem original_physical_mixed_annular_exterior_rate
    (R S : ℝ) (hR : 0 ≤ R) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K J : ℝ),
        0 ≤ K → 0 ≤ J → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ J) →
        (∫⁻ X, originalPhysicalExteriorNonleadingSum A hcA W0 (hst m) R S j
          (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (fun L => ENNReal.ofReal |annularWeight S k q.val L|) X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C*K*J*(gs m : ℝ)) := by
  obtain ⟨C,hC,hMain⟩ := original_physical_exterior_nonleading_pair_wp_mean A T hcA W0 S0
    R S hR j hj gs ns hst hg lam hlam hd
  obtain ⟨D,hD,hUniform⟩ := actual_annular_weight_uniform_bound S
  refine ⟨C*D,mul_nonneg hC hD.le,?_⟩
  filter_upwards [hMain] with m hm
  intro f q K J hK hJ hf hq
  have hWeight := (measurable_annularWeight S k hk q.val q.property.1 J hq).abs.ennreal_ofReal
  have hBound (L : ℝ) : ENNReal.ofReal |annularWeight S k q.val L| ≤ ENNReal.ofReal (D*J) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [max_eq_left hJ] using hUniform k hk q.val q.property.1 J hq L
  refine (hm f _ hWeight K (D*J) hK (by positivity) hf hBound).trans_eq ?_
  congr 1
  ring

end WP.V5.Stage1.MixedCarrierWaist
