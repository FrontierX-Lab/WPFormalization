import Papers.WP.Proof.Topology.FiniteNativeGraphStarHomotopy
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalNativeGraph

abbrev coordinates (K : Type) := ModuleCat.of ℚ (K → ℚ)

lemma equiv_point_coordinate {T K : Type} [TopologicalSpace T] [TopologicalSpace K]
    [TotallyDisconnectedSpace K] [Finite K] (e : ContinuousMap.HomotopyEquiv T K) (x : T) :
    RationalHomology.pointClass T x ≫
      (RationalHomology.homotopyEquivIso e 0 ≪≫ RationalHomology.zeroFiniteIso K).hom =
        ModuleCat.ofHom (RationalHomology.coordinateSingle K (e x)) := by
  rw [Iso.trans_hom, RationalHomology.homotopyEquivIso_hom,
    ← Category.assoc, RationalHomology.pointClass_map]
  exact RationalHomology.pointClass_zeroFiniteIso K (e x)

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X]

abbrev graphObject := TopCat.of (Space d)
abbrev graphHomology (n : ℕ) := RationalHomology.group (Space d) n
abbrev overlapSpace := ↥(stars d ∩ edges d)

def starsH0Iso : RationalHomology.group (stars d) 0 ≅ coordinates V :=
  RationalHomology.homotopyEquivIso (starsHomotopyEquiv d) 0 ≪≫
    RationalHomology.zeroFiniteIso V

def edgesH0Iso : RationalHomology.group (edges d) 0 ≅ coordinates J :=
  RationalHomology.homotopyEquivIso (edgesHomotopyEquiv d) 0 ≪≫
    RationalHomology.zeroFiniteIso J

def overlapH0Iso : RationalHomology.group (overlapSpace d) 0 ≅ coordinates (J × Fin 2) :=
  RationalHomology.homotopyEquivIso (overlapHomotopyEquiv d) 0 ≪≫
    RationalHomology.zeroFiniteIso (J × Fin 2)

def piecesH0Iso : RationalHomology.group (stars d) 0 ⊞ RationalHomology.group (edges d) 0 ≅
    coordinates V ⊞ coordinates J := biprod.mapIso (starsH0Iso d) (edgesH0Iso d)

lemma stars_positive_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group (stars d) n) :=
  IsZero.of_iso (RationalHomology.isZero_positive_of_totallyDisconnected V n hn)
    (RationalHomology.homotopyEquivIso (starsHomotopyEquiv d) n)

lemma edges_positive_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group (edges d) n) :=
  IsZero.of_iso (RationalHomology.isZero_positive_of_totallyDisconnected J n hn)
    (RationalHomology.homotopyEquivIso (edgesHomotopyEquiv d) n)

lemma overlap_positive_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group (overlapSpace d) n) :=
  IsZero.of_iso (RationalHomology.isZero_positive_of_totallyDisconnected (J × Fin 2) n hn)
    (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv d) n)

lemma pieces_positive_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group (stars d) n ⊞ RationalHomology.group (edges d) n) :=
  (biprod_isZero_iff _ _).mpr ⟨stars_positive_isZero d n hn, edges_positive_isZero d n hn⟩

/-- All higher singular homology groups vanish, by the genuine open-cover MV sequence. -/
lemma higher_isZero (n : ℕ) : IsZero (graphHomology d (n + 2)) :=
  (exact_right (graphObject d) (stars d) (edges d) (cover d) (n + 1)).isZero_of_both_isZero
    (pieces_positive_isZero d (n + 2) (by omega))
    (overlap_positive_isZero d (n + 1) (by omega))

/-- The actual signed MV map in finite component coordinates. -/
def endpointMatrix : coordinates (J × Fin 2) ⟶ coordinates V ⊞ coordinates J :=
  (overlapH0Iso d).inv ≫ leftMap (graphObject d) (stars d) (edges d) 0 ≫
    (piecesH0Iso d).hom

lemma endpointMatrix_apply (v : J × Fin 2 → ℚ) :
    endpointMatrix d v = (piecesH0Iso d).hom
      (leftMap (graphObject d) (stars d) (edges d) 0 ((overlapH0Iso d).inv v)) := rfl

lemma endpointMatrix_fst : endpointMatrix d ≫ biprod.fst =
    ModuleCat.ofHom (RationalHomology.finitePushforward (J × Fin 2) V (endpoint d)) := by
  apply (cancel_epi (overlapH0Iso d).hom).mp
  apply RationalHomology.pointClass_hom_ext (overlapSpace d)
  intro x
  simp only [endpointMatrix, Category.assoc, Iso.hom_inv_id_assoc,
    piecesH0Iso, biprod.mapIso_hom, biprod.map_fst]
  rw [← Category.assoc (leftMap (graphObject d) (stars d) (edges d) 0), leftMap_fst]
  rw [← Category.assoc, RationalHomology.pointClass_map]
  rw [show starsH0Iso d = RationalHomology.homotopyEquivIso (starsHomotopyEquiv d) 0 ≪≫
    RationalHomology.zeroFiniteIso V from rfl, equiv_point_coordinate]
  rw [← Category.assoc, show overlapH0Iso d =
    RationalHomology.homotopyEquivIso (overlapHomotopyEquiv d) 0 ≪≫
      RationalHomology.zeroFiniteIso (J × Fin 2) from rfl, equiv_point_coordinate]
  rw [← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single]
  congr 1
  exact congrArg (RationalHomology.coordinateSingle V) (stars_overlap_code d x)

lemma endpointMatrix_snd : endpointMatrix d ≫ biprod.snd =
    -ModuleCat.ofHom (RationalHomology.finitePushforward (J × Fin 2) J Prod.fst) := by
  apply (cancel_epi (overlapH0Iso d).hom).mp
  apply RationalHomology.pointClass_hom_ext (overlapSpace d)
  intro x
  simp only [endpointMatrix, Category.assoc, Iso.hom_inv_id_assoc,
    piecesH0Iso, biprod.mapIso_hom, biprod.map_snd]
  rw [← Category.assoc (leftMap (graphObject d) (stars d) (edges d) 0), leftMap_snd]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp]
  congr 1
  rw [← Category.assoc, RationalHomology.pointClass_map]
  rw [show edgesH0Iso d = RationalHomology.homotopyEquivIso (edgesHomotopyEquiv d) 0 ≪≫
    RationalHomology.zeroFiniteIso J from rfl, equiv_point_coordinate]
  rw [← Category.assoc, show overlapH0Iso d =
    RationalHomology.homotopyEquivIso (overlapHomotopyEquiv d) 0 ≪≫
      RationalHomology.zeroFiniteIso (J × Fin 2) from rfl, equiv_point_coordinate]
  rw [← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single]
  congr 1

abbrev graphDelta := connecting (graphObject d) (stars d) (edges d) (cover d) 0

def deltaCoordinates : graphHomology d 1 →ₗ[ℚ] (J × Fin 2 → ℚ) :=
  (overlapH0Iso d).hom.hom.comp (graphDelta d).hom

lemma deltaCoordinates_injective : Function.Injective (deltaCoordinates d) := by
  have hm : Mono (graphDelta d) :=
    (exact_right (graphObject d) (stars d) (edges d) (cover d) 0).mono_g
      ((pieces_positive_isZero d 1 (by decide)).eq_of_src _ _)
  exact (overlapH0Iso d).toLinearEquiv.injective.comp
    ((ModuleCat.mono_iff_injective (graphDelta d)).mp hm)

lemma endpointMatrix_delta (x : graphHomology d 1) :
    endpointMatrix d (deltaCoordinates d x) = 0 := by
  have he : LinearMap.range (graphDelta d).hom =
      LinearMap.ker (leftMap (graphObject d) (stars d) (edges d) 0).hom :=
    (exact_left (graphObject d) (stars d) (edges d) (cover d) 0).moduleCat_range_eq_ker
  have hx : leftMap (graphObject d) (stars d) (edges d) 0 (graphDelta d x) = 0 :=
    he.le ⟨x, rfl⟩
  rw [endpointMatrix_apply]
  change (piecesH0Iso d).hom (leftMap (graphObject d) (stars d) (edges d) 0
    ((overlapH0Iso d).inv ((overlapH0Iso d).hom (graphDelta d x)))) = 0
  rw [Iso.hom_inv_id_apply, hx, map_zero]

def deltaKernelMap : graphHomology d 1 →ₗ[ℚ] LinearMap.ker (endpointMatrix d).hom :=
  (deltaCoordinates d).codRestrict _ (endpointMatrix_delta d)

lemma deltaKernelMap_bijective : Function.Bijective (deltaKernelMap d) := by
  constructor
  · intro x y h
    exact deltaCoordinates_injective d (congrArg Subtype.val h)
  · intro v
    let y := (overlapH0Iso d).inv v.val
    have hy : leftMap (graphObject d) (stars d) (edges d) 0 y = 0 := by
      apply (piecesH0Iso d).toLinearEquiv.injective
      change endpointMatrix d v.val = (piecesH0Iso d).hom 0
      rw [map_zero]
      exact v.property
    have he : LinearMap.range (graphDelta d).hom =
        LinearMap.ker (leftMap (graphObject d) (stars d) (edges d) 0).hom :=
      (exact_left (graphObject d) (stars d) (edges d) (cover d) 0).moduleCat_range_eq_ker
    obtain ⟨x, hx⟩ := he.ge hy
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change (overlapH0Iso d).hom (graphDelta d x) = v.val
    rw [hx]
    simp only [y, Iso.inv_hom_id_apply]

/-- H1 is the kernel of the actual signed endpoint matrix, including loops and parallel edges. -/
def firstKernelEquiv : graphHomology d 1 ≃ₗ[ℚ] LinearMap.ker (endpointMatrix d).hom :=
  LinearEquiv.ofBijective (deltaKernelMap d) (deltaKernelMap_bijective d)

def componentMap : coordinates V ⊞ coordinates J ⟶ graphHomology d 0 :=
  (piecesH0Iso d).inv ≫ sumMap (graphObject d) (stars d) (edges d) (cover d) 0

lemma componentMap_apply (v : (coordinates V ⊞ coordinates J : ModuleCat ℚ)) :
    componentMap d v = sumMap (graphObject d) (stars d) (edges d) (cover d) 0
      ((piecesH0Iso d).inv v) := rfl

lemma componentMap_surjective : Function.Surjective (componentMap d) := by
  have := sumMap_zero_epi (graphObject d) (stars d) (edges d) (cover d)
  exact (ModuleCat.epi_iff_surjective (componentMap d)).mp (by
    dsimp only [componentMap]
    infer_instance)

lemma componentMap_ker : LinearMap.ker (componentMap d).hom =
    LinearMap.range (endpointMatrix d).hom := by
  have he : LinearMap.range (leftMap (graphObject d) (stars d) (edges d) 0).hom =
      LinearMap.ker (sumMap (graphObject d) (stars d) (edges d) (cover d) 0).hom :=
    (exact_middle (graphObject d) (stars d) (edges d) (cover d) 0).moduleCat_range_eq_ker
  ext v
  constructor
  · intro hv
    have hv' : sumMap (graphObject d) (stars d) (edges d) (cover d) 0
        ((piecesH0Iso d).inv v) = 0 := hv
    obtain ⟨u, hu⟩ := he.ge hv'
    refine ⟨(overlapH0Iso d).hom u, ?_⟩
    rw [endpointMatrix_apply, Iso.hom_inv_id_apply, hu, Iso.inv_hom_id_apply]
  · rintro ⟨u, rfl⟩
    have hu : sumMap (graphObject d) (stars d) (edges d) (cover d) 0
        (leftMap (graphObject d) (stars d) (edges d) 0 ((overlapH0Iso d).inv u)) = 0 :=
      he.le ⟨(overlapH0Iso d).inv u, rfl⟩
    change componentMap d (endpointMatrix d u) = 0
    rw [componentMap_apply, endpointMatrix_apply, Iso.hom_inv_id_apply]
    exact hu

/-- H0 is the cokernel of the same actual map. -/
def zeroCokernelEquiv : graphHomology d 0 ≃ₗ[ℚ]
    ((coordinates V ⊞ coordinates J : ModuleCat ℚ) ⧸
      LinearMap.range (endpointMatrix d).hom) :=
  (LinearMap.quotKerEquivOfSurjective (componentMap d).hom (componentMap_surjective d)).symm.trans
    (Submodule.quotEquivOfEq _ _ (componentMap_ker d))

/-- Finiteness comes from real kernel/cokernel identifications or true zero objects. -/
theorem finite (n : ℕ) : Module.Finite ℚ (graphHomology d n) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype J := Fintype.ofFinite J
  let : Module.Finite ℚ (coordinates V ⊞ coordinates J : ModuleCat ℚ) :=
    (ModuleCat.biprodIsoProd (coordinates V) (coordinates J)).symm.toLinearEquiv.finiteDimensional
  cases n with
  | zero => exact Module.Finite.of_surjective (componentMap d).hom (componentMap_surjective d)
  | succ n =>
    cases n with
    | zero => exact (firstKernelEquiv d).symm.finiteDimensional
    | succ n =>
      let : Subsingleton (graphHomology d (n + 2)) :=
        ModuleCat.isZero_iff_subsingleton.mp (higher_isZero d n)
      infer_instance

/-- Integer Euler identity after actual singular finite dimensionality,
valid also for empty graphs. -/
theorem euler_identity :
    (Module.finrank ℚ (graphHomology d 0) : ℤ) - Module.finrank ℚ (graphHomology d 1) =
      (Nat.card V : ℤ) - Nat.card J := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype J := Fintype.ofFinite J
  let : Module.Finite ℚ (graphHomology d 0) := finite d 0
  let : Module.Finite ℚ (graphHomology d 1) := finite d 1
  let : Module.Finite ℚ (coordinates V ⊞ coordinates J : ModuleCat ℚ) :=
    (ModuleCat.biprodIsoProd (coordinates V) (coordinates J)).symm.toLinearEquiv.finiteDimensional
  have hk := (firstKernelEquiv d).finrank_eq
  have hc := (zeroCokernelEquiv d).finrank_eq
  have hr := (endpointMatrix d).hom.finrank_range_add_finrank_ker
  have hq := (LinearMap.range (endpointMatrix d).hom).finrank_quotient_add_finrank
  have hp : Module.finrank ℚ (coordinates V ⊞ coordinates J : ModuleCat ℚ) =
      Nat.card V + Nat.card J := by
    rw [(ModuleCat.biprodIsoProd (coordinates V) (coordinates J)).toLinearEquiv.finrank_eq,
      Module.finrank_prod]
    simp
  have hl : Module.finrank ℚ (J × Fin 2 → ℚ) = 2 * Nat.card J := by
    simp [Nat.mul_comm]
  rw [← hk, hl] at hr
  rw [← hc, hp] at hq
  omega

end WP.Topology.RationalNativeGraph
