import Papers.WP.Proof.Topology.RationalCircleOpenCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open WP.Topology WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalCircle

abbrev Qobj := RationalHomology.coefficient
local instance : ContractibleSpace first := firstContractible
local instance : ContractibleSpace second := secondContractible
local instance : ContractibleSpace lowerComponent := lowerContractible
local instance : ContractibleSpace upperComponent := upperContractible

def twoCoordinatesIso : Qobj ⊞ Qobj ≅ ModuleCat.of ℚ (Fin 2 → ℚ) :=
  ModuleCat.biprodIsoProd Qobj Qobj ≪≫
    (LinearEquiv.finTwoArrow ℚ ℚ).symm.toModuleIso

lemma twoCoordinates_inv_fst : twoCoordinatesIso.inv ≫ biprod.fst =
    ModuleCat.ofHom (LinearMap.proj (0 : Fin 2)) := by
  unfold twoCoordinatesIso
  simp only [Iso.trans_inv, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst]
  rfl

lemma twoCoordinates_inv_snd : twoCoordinatesIso.inv ≫ biprod.snd =
    ModuleCat.ofHom (LinearMap.proj (1 : Fin 2)) := by
  unfold twoCoordinatesIso
  simp only [Iso.trans_inv, Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
  rfl

lemma twoCoordinates_zero (x : (Qobj ⊞ Qobj : ModuleCat ℚ)) :
    twoCoordinatesIso.hom x 0 = (biprod.fst : Qobj ⊞ Qobj ⟶ Qobj) x := by
  have h : twoCoordinatesIso.hom ≫ ModuleCat.ofHom (LinearMap.proj (0 : Fin 2)) =
      biprod.fst := by
    rw [← twoCoordinates_inv_fst, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact congrArg (fun f => f x) h

lemma twoCoordinates_one (x : (Qobj ⊞ Qobj : ModuleCat ℚ)) :
    twoCoordinatesIso.hom x 1 = (biprod.snd : Qobj ⊞ Qobj ⟶ Qobj) x := by
  have h : twoCoordinatesIso.hom ≫ ModuleCat.ofHom (LinearMap.proj (1 : Fin 2)) =
      biprod.snd := by
    rw [← twoCoordinates_inv_snd, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact congrArg (fun f => f x) h

lemma twoCoordinates_sum : twoCoordinatesIso.hom ≫
    ModuleCat.ofHom (RationalHomology.sumCoordinates (Fin 2)) =
      biprod.desc (𝟙 Qobj) (𝟙 Qobj) := by
  ext x
  change RationalHomology.sumCoordinates (Fin 2) (twoCoordinatesIso.hom x) = _
  rw [RationalInterval.sumCoordinates_two]
  have hd : (biprod.desc (𝟙 Qobj) (𝟙 Qobj) : Qobj ⊞ Qobj ⟶ Qobj) =
      biprod.fst + biprod.snd := by simp [biprod.desc_eq]
  rw [hd]
  exact congrArg₂ (· + ·) (twoCoordinates_zero x) (twoCoordinates_one x)

def overlapPartsIso (n : ℕ) :
    RationalHomology.group lowerComponent n ⊞ RationalHomology.group upperComponent n ≅
      RationalHomology.group overlap n :=
  disjointHomologyIso (TopCat.of overlap) lowerComponent upperComponent
    components_cover components_disjoint n

def overlapH0Iso : RationalHomology.group overlap 0 ≅ ModuleCat.of ℚ (Fin 2 → ℚ) :=
  (overlapPartsIso 0).symm ≪≫
    biprod.mapIso (RationalHomology.contractibleH0Iso lowerComponent)
      (RationalHomology.contractibleH0Iso upperComponent) ≪≫ twoCoordinatesIso

def piecesH0Iso : RationalHomology.group first 0 ⊞ RationalHomology.group second 0 ≅
    ModuleCat.of ℚ (Fin 2 → ℚ) :=
  biprod.mapIso (RationalHomology.contractibleH0Iso first)
    (RationalHomology.contractibleH0Iso second) ≪≫ twoCoordinatesIso

lemma lower_point_coordinate (x : lowerComponent) :
    overlapH0Iso.hom (RationalHomology.pointClass overlap x.val 1) = ![1, 0] := by
  have hp : RationalHomology.pointClass lowerComponent x ≫ biprod.inl ≫
      (overlapPartsIso 0).hom = RationalHomology.pointClass overlap x.val := by
    change RationalHomology.pointClass lowerComponent x ≫ biprod.inl ≫
      sumMap (TopCat.of overlap) lowerComponent upperComponent components_cover 0 = _
    rw [inl_sumMap (TopCat.of overlap) lowerComponent upperComponent components_cover 0]
    exact RationalHomology.pointClass_map ⟨Subtype.val, continuous_subtype_val⟩ x
  have hc : RationalHomology.pointClass overlap x.val ≫ overlapH0Iso.hom =
      biprod.inl ≫ twoCoordinatesIso.hom := by
    rw [← hp]
    simp only [overlapH0Iso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, biprod.mapIso_hom, biprod.inl_map_assoc]
    change RationalHomology.pointClass lowerComponent x ≫
      (TopCat.of lowerComponent).singularHomology₀ε Qobj ≫ biprod.inl ≫
        twoCoordinatesIso.hom = _
    rw [RationalHomology.pointClass_augmentation_assoc]
  have h := congrArg (fun f : Qobj ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) => f (1 : ℚ)) hc
  change overlapH0Iso.hom (RationalHomology.pointClass overlap x.val 1) = _ at h
  rw [h]
  funext j
  fin_cases j
  · change twoCoordinatesIso.hom ((biprod.inl : Qobj ⟶ Qobj ⊞ Qobj) 1) 0 = 1
    rw [twoCoordinates_zero]
    exact congrArg (fun f : Qobj ⟶ Qobj => f (1 : ℚ)) biprod.inl_fst
  · change twoCoordinatesIso.hom ((biprod.inl : Qobj ⟶ Qobj ⊞ Qobj) 1) 1 = 0
    rw [twoCoordinates_one]
    exact congrArg (fun f : Qobj ⟶ Qobj => f (1 : ℚ)) biprod.inl_snd

lemma upper_point_coordinate (x : upperComponent) :
    overlapH0Iso.hom (RationalHomology.pointClass overlap x.val 1) = ![0, 1] := by
  have hp : RationalHomology.pointClass upperComponent x ≫ biprod.inr ≫
      (overlapPartsIso 0).hom = RationalHomology.pointClass overlap x.val := by
    change RationalHomology.pointClass upperComponent x ≫ biprod.inr ≫
      sumMap (TopCat.of overlap) lowerComponent upperComponent components_cover 0 = _
    rw [inr_sumMap (TopCat.of overlap) lowerComponent upperComponent components_cover 0]
    exact RationalHomology.pointClass_map ⟨Subtype.val, continuous_subtype_val⟩ x
  have hc : RationalHomology.pointClass overlap x.val ≫ overlapH0Iso.hom =
      biprod.inr ≫ twoCoordinatesIso.hom := by
    rw [← hp]
    simp only [overlapH0Iso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, biprod.mapIso_hom, biprod.inr_map_assoc]
    change RationalHomology.pointClass upperComponent x ≫
      (TopCat.of upperComponent).singularHomology₀ε Qobj ≫ biprod.inr ≫
        twoCoordinatesIso.hom = _
    rw [RationalHomology.pointClass_augmentation_assoc]
  have h := congrArg (fun f : Qobj ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) => f (1 : ℚ)) hc
  change overlapH0Iso.hom (RationalHomology.pointClass overlap x.val 1) = _ at h
  rw [h]
  funext j
  fin_cases j
  · change twoCoordinatesIso.hom ((biprod.inr : Qobj ⟶ Qobj ⊞ Qobj) 1) 0 = 0
    rw [twoCoordinates_zero]
    exact congrArg (fun f : Qobj ⟶ Qobj => f (1 : ℚ)) biprod.inr_fst
  · change twoCoordinatesIso.hom ((biprod.inr : Qobj ⟶ Qobj ⊞ Qobj) 1) 1 = 1
    rw [twoCoordinates_one]
    exact congrArg (fun f : Qobj ⟶ Qobj => f (1 : ℚ)) biprod.inr_snd

lemma overlap_positive_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group overlap n) := by
  have hz : IsZero (RationalHomology.group lowerComponent n ⊞
      RationalHomology.group upperComponent n) := (biprod_isZero_iff _ _).mpr
    ⟨RationalHomology.isZero_positive_of_contractible _ n hn,
      RationalHomology.isZero_positive_of_contractible _ n hn⟩
  exact hz.of_iso (overlapPartsIso n).symm

lemma overlapH0Iso_augmentation : overlapH0Iso.hom ≫
    ModuleCat.ofHom (RationalHomology.sumCoordinates (Fin 2)) =
      (TopCat.of overlap).singularHomology₀ε Qobj := by
  apply (cancel_epi (overlapPartsIso 0).hom).mp
  simp only [overlapH0Iso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]
  rw [Category.assoc, twoCoordinates_sum]
  apply biprod.hom_ext'
  · simp only [biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc,
      Category.comp_id]
    change (TopCat.of lowerComponent).singularHomology₀ε Qobj =
      (biprod.inl ≫ sumMap (TopCat.of overlap) lowerComponent upperComponent
        components_cover 0) ≫ (TopCat.of overlap).singularHomology₀ε Qobj
    rw [inl_sumMap]
    exact (RationalHomology.augmentation_naturality
      ⟨Subtype.val, continuous_subtype_val⟩).symm
  · simp only [biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc,
      Category.comp_id]
    change (TopCat.of upperComponent).singularHomology₀ε Qobj =
      (biprod.inr ≫ sumMap (TopCat.of overlap) lowerComponent upperComponent
        components_cover 0) ≫ (TopCat.of overlap).singularHomology₀ε Qobj
    rw [inr_sumMap]
    exact (RationalHomology.augmentation_naturality
      ⟨Subtype.val, continuous_subtype_val⟩).symm


lemma piecesH0Iso_zero
    (y : (RationalHomology.group first 0 ⊞ RationalHomology.group second 0 : ModuleCat ℚ)) :
    piecesH0Iso.hom y 0 = (TopCat.of first).singularHomology₀ε Qobj
      ((biprod.fst : RationalHomology.group first 0 ⊞ RationalHomology.group second 0 ⟶
        RationalHomology.group first 0) y) := by
  change twoCoordinatesIso.hom
    (biprod.map (RationalHomology.contractibleH0Iso first).hom
      (RationalHomology.contractibleH0Iso second).hom y) 0 = _
  rw [twoCoordinates_zero]
  exact congrArg
    (fun f : RationalHomology.group first 0 ⊞ RationalHomology.group second 0 ⟶ Qobj => f y)
    (biprod.map_fst _ _)

lemma piecesH0Iso_one
    (y : (RationalHomology.group first 0 ⊞ RationalHomology.group second 0 : ModuleCat ℚ)) :
    piecesH0Iso.hom y 1 = (TopCat.of second).singularHomology₀ε Qobj
      ((biprod.snd : RationalHomology.group first 0 ⊞ RationalHomology.group second 0 ⟶
        RationalHomology.group second 0) y) := by
  change twoCoordinatesIso.hom
    (biprod.map (RationalHomology.contractibleH0Iso first).hom
      (RationalHomology.contractibleH0Iso second).hom y) 1 = _
  rw [twoCoordinates_one]
  exact congrArg
    (fun f : RationalHomology.group first 0 ⊞ RationalHomology.group second 0 ⟶ Qobj => f y)
    (biprod.map_snd _ _)

/-- The actual signed diagonal, in the two genuine component/augmentation coordinates. -/
lemma signed_matrix (y : RationalHomology.group overlap 0) :
    piecesH0Iso.hom (leftMap (TopCat.of circle) first second 0 y) =
      ![RationalHomology.sumCoordinates (Fin 2) (overlapH0Iso.hom y),
        -RationalHomology.sumCoordinates (Fin 2) (overlapH0Iso.hom y)] := by
  have hf : leftMap (TopCat.of circle) first second 0 ≫ biprod.fst ≫
      (TopCat.of first).singularHomology₀ε Qobj =
        (TopCat.of overlap).singularHomology₀ε Qobj := by
    rw [leftMap_fst_assoc]
    exact RationalHomology.augmentation_naturality _
  have hg : leftMap (TopCat.of circle) first second 0 ≫ biprod.snd ≫
      (TopCat.of second).singularHomology₀ε Qobj =
        -(TopCat.of overlap).singularHomology₀ε Qobj := by
    rw [leftMap_snd_assoc, Preadditive.neg_comp, RationalHomology.augmentation_naturality]
  have ha := congrArg (fun f => f y) overlapH0Iso_augmentation
  funext j
  fin_cases j
  · change piecesH0Iso.hom (leftMap (TopCat.of circle) first second 0 y) 0 = _
    rw [piecesH0Iso_zero]
    exact (congrArg (fun f => f y) hf).trans ha.symm
  · change piecesH0Iso.hom (leftMap (TopCat.of circle) first second 0 y) 1 = _
    rw [piecesH0Iso_one]
    exact (congrArg (fun f => f y) hg).trans (congrArg Neg.neg ha.symm)

lemma leftMap_zero_iff (y : RationalHomology.group overlap 0) :
    leftMap (TopCat.of circle) first second 0 y = 0 ↔
      RationalHomology.sumCoordinates (Fin 2) (overlapH0Iso.hom y) = 0 := by
  constructor
  · intro hy
    have h := congrArg (fun v : Fin 2 → ℚ => v 0) (signed_matrix y)
    change piecesH0Iso.hom (leftMap (TopCat.of circle) first second 0 y) 0 =
      RationalHomology.sumCoordinates (Fin 2) (overlapH0Iso.hom y) at h
    rw [hy, map_zero] at h
    exact h.symm
  · intro hy
    apply piecesH0Iso.toLinearEquiv.injective
    change piecesH0Iso.hom (leftMap (TopCat.of circle) first second 0 y) =
      piecesH0Iso.hom 0
    rw [signed_matrix, hy, map_zero]
    change ![(0 : ℚ), -0] = (0 : Fin 2 → ℚ)
    funext j
    fin_cases j <;> norm_num

abbrev circleDelta := connecting (TopCat.of circle) first second cover 0

def deltaCoordinates : RationalHomology.group circle 1 →ₗ[ℚ] (Fin 2 → ℚ) :=
  overlapH0Iso.hom.hom.comp circleDelta.hom

lemma deltaCoordinates_sum (x : RationalHomology.group circle 1) :
    RationalHomology.sumCoordinates (Fin 2) (deltaCoordinates x) = 0 := by
  have he : LinearMap.range circleDelta.hom =
      LinearMap.ker (leftMap (TopCat.of circle) first second 0).hom :=
    (exact_left (TopCat.of circle) first second cover 0).moduleCat_range_eq_ker
  have hx : leftMap (TopCat.of circle) first second 0 (circleDelta x) = 0 :=
    he.le ⟨x, rfl⟩
  exact (leftMap_zero_iff _).mp hx

lemma positive_pieces_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (RationalHomology.group first n ⊞ RationalHomology.group second n) :=
  (biprod_isZero_iff _ _).mpr
    ⟨RationalHomology.isZero_positive_of_contractible _ n hn,
      RationalHomology.isZero_positive_of_contractible _ n hn⟩

lemma deltaCoordinates_injective : Function.Injective deltaCoordinates := by
  have hm : Mono circleDelta :=
    (exact_right (TopCat.of circle) first second cover 0).mono_g
      ((positive_pieces_isZero 1 (by decide)).eq_of_src _ _)
  exact overlapH0Iso.toLinearEquiv.injective.comp
    ((ModuleCat.mono_iff_injective circleDelta).mp hm)

def deltaKernelMap : RationalHomology.group circle 1 →ₗ[ℚ]
    LinearMap.ker (RationalHomology.sumCoordinates (Fin 2)) :=
  deltaCoordinates.codRestrict _ deltaCoordinates_sum

lemma deltaKernelMap_bijective : Function.Bijective deltaKernelMap := by
  constructor
  · intro x y h
    exact deltaCoordinates_injective (congrArg Subtype.val h)
  · intro v
    let y := overlapH0Iso.inv v.val
    have hy : leftMap (TopCat.of circle) first second 0 y = 0 := by
      apply (leftMap_zero_iff y).mpr
      have hv := v.property
      change RationalHomology.sumCoordinates (Fin 2) v.val = 0 at hv
      simpa only [y, Iso.inv_hom_id_apply] using hv
    have he : LinearMap.range circleDelta.hom =
        LinearMap.ker (leftMap (TopCat.of circle) first second 0).hom :=
      (exact_left (TopCat.of circle) first second cover 0).moduleCat_range_eq_ker
    have hyr : y ∈ LinearMap.range circleDelta.hom := he.ge hy
    obtain ⟨x, hx⟩ := hyr
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change overlapH0Iso.hom (circleDelta x) = v.val
    rw [hx]
    simp only [y, Iso.inv_hom_id_apply]

def deltaKernelEquiv : RationalHomology.group circle 1 ≃ₗ[ℚ]
    LinearMap.ker (RationalHomology.sumCoordinates (Fin 2)) :=
  LinearEquiv.ofBijective deltaKernelMap deltaKernelMap_bijective

def circleH1Iso : RationalHomology.group circle 1 ≅ Qobj :=
  (deltaKernelEquiv.trans RationalInterval.differenceEquiv.symm).toModuleIso

/-- Normalized by the actual MV connecting map and ordered components, not geometric orientation. -/
def circleGenerator : RationalHomology.group circle 1 := circleH1Iso.inv 1

lemma delta_generator_coordinates : deltaCoordinates circleGenerator = ![-1, 1] := by
  have h := (deltaKernelEquiv.trans RationalInterval.differenceEquiv.symm).apply_symm_apply
    (1 : ℚ)
  change RationalInterval.differenceEquiv.symm (deltaKernelEquiv circleGenerator) = 1 at h
  have hh := congrArg RationalInterval.differenceEquiv h
  simp only [LinearEquiv.apply_symm_apply] at hh
  exact congrArg Subtype.val hh

lemma delta_generator_points : circleDelta circleGenerator =
    RationalHomology.pointClass overlap upperPoint.val 1 -
      RationalHomology.pointClass overlap lowerPoint.val 1 := by
  apply overlapH0Iso.toLinearEquiv.injective
  change deltaCoordinates circleGenerator = overlapH0Iso.hom
    (RationalHomology.pointClass overlap upperPoint.val 1 -
      RationalHomology.pointClass overlap lowerPoint.val 1)
  rw [map_sub, upper_point_coordinate, lower_point_coordinate, delta_generator_coordinates]
  funext j
  fin_cases j
  · change (-1 : ℚ) = 0 - 1
    norm_num
  · change (1 : ℚ) = 1 - 0
    norm_num

def circleH0Iso : RationalHomology.group circle 0 ≅ Qobj :=
  asIso ((TopCat.of circle).singularHomology₀ε Qobj)

lemma circle_higher_isZero (n : ℕ) (hn : 2 ≤ n) :
    IsZero (RationalHomology.group circle n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact (exact_right (TopCat.of circle) first second cover (m + 1)).isZero_of_both_isZero
    (positive_pieces_isZero (m + 2) (by omega))
    (overlap_positive_isZero (m + 1) (by omega))

lemma circle_finite (n : ℕ) : Module.Finite ℚ (RationalHomology.group circle n) := by
  rcases n with _ | _ | n
  · exact circleH0Iso.symm.toLinearEquiv.finiteDimensional
  · exact circleH1Iso.symm.toLinearEquiv.finiteDimensional
  · let : Subsingleton (RationalHomology.group circle (n + 2)) :=
      ModuleCat.isZero_iff_subsingleton.mp (circle_higher_isZero _ (by omega))
    infer_instance

lemma circle_finrank (n : ℕ) : Module.finrank ℚ (RationalHomology.group circle n) =
    if n = 0 ∨ n = 1 then 1 else 0 := by
  have := circle_finite n
  rcases n with _ | _ | n
  · rw [circleH0Iso.toLinearEquiv.finrank_eq]
    simp
  · rw [circleH1Iso.toLinearEquiv.finrank_eq]
    simp
  · let : Subsingleton (RationalHomology.group circle (n + 2)) :=
      ModuleCat.isZero_iff_subsingleton.mp (circle_higher_isZero _ (by omega))
    change Module.finrank ℚ (RationalHomology.group circle (n + 2)) = 0
    exact Module.finrank_zero_of_subsingleton

end WP.Topology.RationalCircle
