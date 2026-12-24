import Papers.WP.Proof.Topology.ActualFiniteBoundaryHomology
import Mathlib.Algebra.Exact.Sequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set
open WP.Topology WP.Topology.RationalHomology WP.Topology.RationalMayerVietoris
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "χQ" => finiteCutBettiEuler Δ hf F hs hd z hz
local notation "χE" => finiteCutEvenBettiEuler Δ hf F hs hd z hz

/-- The true whole canonical double, retaining both original-copy projection triangles. -/
theorem exists_actual_finiteCut_canonical_double_triangles (hB : (B).Nonempty) :
    ∃ i : BoundaryWall C, ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ (S).Point,
      (∀ p, e (finiteCutDoubleLeft Δ F z hB p) = P p) ∧
      (∀ p, e (finiteCutDoubleRight Δ F z hB p) =
        wallRightMap Γ C z (finiteCutEvenBase Δ F z hz) i p) ∧
      (∀ x y, e.symm y = x ↔ e x = y) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨ho, i, e, hL, hR, _hfib, _hdist, _hproj, hinv⟩ :=
    exists_actual_finiteCut_even_metric_double Δ hf F hs hd z hz hB
  exact ⟨i, e, hL, hR, hinv⟩

/-- The actual open-cover MV sequence gives the old three-term Betti Euler, preserving H₂. -/
theorem finiteCutEven_double_euler (hB : (B).Nonempty) : χE = 2 * χQ := by
  classical
  let : Nonempty B := hB.to_subtype
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let D := finiteCutMetricDouble Δ F z hB
  let L := finiteCutDoubleLeft Δ F z hB
  let R := finiteCutDoubleRight Δ F z hB
  obtain ⟨_i, eD, _hDL, _hDR, _hinv⟩ :=
    exists_actual_finiteCut_canonical_double_triangles Δ hf F hs hd z hz hB
  obtain ⟨K, _hKo, _hBK, hUo, hVo, hcover, hinter, _HU, _HV, eU, eV, eK, _hwhole⟩ :=
    exists_actual_finiteCut_native_cover_homotopies Δ hf F hs hd z hz hB
  let U : Set D := range L ∪ K
  let V : Set D := range R ∪ K
  have cov (x : D) : x ∈ interior U ∨ x ∈ interior V := by
    rw [hUo.interior_eq, hVo.interior_eq]
    exact (Set.ext_iff.mp hcover x).mpr (mem_univ x)
  let eI : ContinuousMap.HomotopyEquiv ↥(U ∩ V) B :=
    (Homeomorph.setCongr hinter).toHomotopyEquiv.trans eK
  let total : ℕ → ModuleCat ℚ := fun n => group D n
  let overlap : ℕ → ModuleCat ℚ := fun n => group ↥(U ∩ V) n
  let pieces : ℕ → ModuleCat ℚ := fun n => group U n ⊞ group V n
  have htotal (n : ℕ) : Module.Finite ℚ (total n) := by
    have hS : Module.Finite ℚ (group (S).Point n) :=
      RationalActualCoreEuler.orbit_finite E (finiteCutEven_finite_area Δ hf F hs hd z hz) n
    let := hS
    exact (homotopyEquivIso eD.toHomeomorph.toHomotopyEquiv n).symm.toLinearEquiv.finiteDimensional
  have hpieces (n : ℕ) : Module.Finite ℚ (pieces n) := by
    let := finiteCutHomology_finite Δ hf F hs hd z hz n
    let := (homotopyEquivIso eU n).symm.toLinearEquiv.finiteDimensional
    let := (homotopyEquivIso eV n).symm.toLinearEquiv.finiteDimensional
    exact (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv.finiteDimensional
  have hoverlap (n : ℕ) : Module.Finite ℚ (overlap n) := by
    let := finiteCutBoundaryHomology_finite Δ F hs hd z hz n
    exact (homotopyEquivIso eI n).symm.toLinearEquiv.finiteDimensional
  have hpRank (n : ℕ) : Module.finrank ℚ (pieces n) =
      2 * Module.finrank ℚ (group (Q).Point n) := by
    let := finiteCutHomology_finite Δ hf F hs hd z hz n
    let := (homotopyEquivIso eU n).symm.toLinearEquiv.finiteDimensional
    let := (homotopyEquivIso eV n).symm.toLinearEquiv.finiteDimensional
    rw [(ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
      finrank_eq_of_homotopyEquiv eU, finrank_eq_of_homotopyEquiv eV]
    omega
  have hiRank (n : ℕ) : Module.finrank ℚ (overlap n) =
      if n = 0 ∨ n = 1 then Nat.card (ConnectedComponents B) else 0 := by
    rw [finrank_eq_of_homotopyEquiv eI]
    exact finiteCutBoundaryHomology_finrank Δ F hs hd z hz n
  have htRank (n : ℕ) : Module.finrank ℚ (total n) =
      Module.finrank ℚ (group (S).Point n) :=
    finrank_eq_of_homotopyEquiv eD.toHomeomorph.toHomotopyEquiv n
  have hiZero : IsZero (overlap 2) :=
    (finiteCutBoundaryHomology_higher_isZero Δ F hs hd z hz 2 (by omega)).of_iso
      (homotopyEquivIso eI 2)
  let Y : Fin 8 → ModuleCat ℚ := ![pieces 2, total 2, overlap 1, pieces 1,
    total 1, overlap 0, pieces 0, total 0]
  let maps : (i : Fin 7) → Y i.castSucc ⟶ Y i.succ := fun
    | ⟨0, _⟩ => sumMap (TopCat.of D) U V cov 2
    | ⟨1, _⟩ => connecting (TopCat.of D) U V cov 1
    | ⟨2, _⟩ => leftMap (TopCat.of D) U V 1
    | ⟨3, _⟩ => sumMap (TopCat.of D) U V cov 1
    | ⟨4, _⟩ => connecting (TopCat.of D) U V cov 0
    | ⟨5, _⟩ => leftMap (TopCat.of D) U V 0
    | ⟨6, _⟩ => sumMap (TopCat.of D) U V cov 0
    | ⟨n + 7, h⟩ => False.elim (by omega)
  let : ∀ i : Fin 8, Module.Finite ℚ (Y i) := fun i => by
    fin_cases i
    · exact hpieces 2
    · exact htotal 2
    · exact hoverlap 1
    · exact hpieces 1
    · exact htotal 1
    · exact hoverlap 0
    · exact hpieces 0
    · exact htotal 0
  have hi : Function.Injective (maps 0).hom := by
    have hm : Mono (sumMap (TopCat.of D) U V cov 2) :=
      (exact_middle (TopCat.of D) U V cov 2).mono_g (hiZero.eq_of_src _ _)
    exact (ModuleCat.mono_iff_injective _).mp hm
  have hsurr : Function.Surjective (maps (Fin.last 6)).hom := by
    change Function.Surjective (sumMap (TopCat.of D) U V cov 0).hom
    have := sumMap_zero_epi (TopCat.of D) U V cov
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hex (i : Fin 6) : Function.Exact (maps i.castSucc).hom (maps i.succ).hom := by
    fin_cases i
    · exact LinearMap.exact_iff.mpr
        (exact_right (TopCat.of D) U V cov 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of D) U V cov 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of D) U V cov 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_right (TopCat.of D) U V cov 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of D) U V cov 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of D) U V cov 0).moduleCat_range_eq_ker.symm
  have he := Module.sum_neg_one_pow_finrank_eq_zero_of_exact (k := ℚ)
    (fun i : Fin 8 => (Y i : Type)) (fun i => (maps i).hom) hi hex hsurr
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ] at he
  norm_num only at he
  simp only [one_mul, neg_one_mul, add_zero] at he
  change (Module.finrank ℚ (pieces 2) : ℤ) +
    (-(Module.finrank ℚ (total 2) : ℤ) +
      ((Module.finrank ℚ (overlap 1) : ℤ) +
        (-(Module.finrank ℚ (pieces 1) : ℤ) +
          ((Module.finrank ℚ (total 1) : ℤ) +
            (-(Module.finrank ℚ (overlap 0) : ℤ) +
              ((Module.finrank ℚ (pieces 0) : ℤ) +
                -(Module.finrank ℚ (total 0) : ℤ))))))) = 0 at he
  rw [hpRank, hpRank, hpRank, hiRank, hiRank, htRank, htRank, htRank] at he
  norm_num only [reduceCtorEq, or_true, true_or, ite_true, Nat.cast_mul, Nat.cast_ofNat] at he
  change (Module.finrank ℚ (group (S).Point 0) : ℤ) -
    Module.finrank ℚ (group (S).Point 1) + Module.finrank ℚ (group (S).Point 2) =
    2 * ((Module.finrank ℚ (group (Q).Point 0) : ℤ) -
      Module.finrank ℚ (group (Q).Point 1) + Module.finrank ℚ (group (Q).Point 2))
  omega

end WP.Geometry.HyperbolicModel.FiniteCut
