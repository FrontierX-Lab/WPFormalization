import Papers.WP.Proof.Topology.SingleDiskCharacteristicCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric unitInterval _root_.Topology
open WP.Topology.RationalNativeGraph

namespace WP.Topology.RationalSingleDisk

abbrev OuterDisk := {x : Disk // innerRadius < ‖x.val‖}
abbrev Annulus := {x : Plane // innerRadius < ‖x‖ ∧ ‖x‖ < outerRadius}

lemma outer_norm_pos (x : OuterDisk) : 0 < ‖x.val.val‖ := radii.1.trans x.property

def radialScale (t : I) (x : OuterDisk) : ℝ := (1 - (t : ℝ)) + (t : ℝ) / ‖x.val.val‖

def radialPlane (t : I) (x : OuterDisk) : Plane := radialScale t x • x.val.val

lemma radialScale_nonneg (t : I) (x : OuterDisk) : 0 ≤ radialScale t x :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (outer_norm_pos x).le)

lemma radial_norm (t : I) (x : OuterDisk) :
    ‖radialPlane t x‖ = (1 - (t : ℝ)) * ‖x.val.val‖ + (t : ℝ) := by
  rw [radialPlane, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialScale_nonneg t x)]
  dsimp only [radialScale]
  rw [add_mul, div_mul_cancel₀ _ (outer_norm_pos x).ne']

def radial (t : I) (x : OuterDisk) : OuterDisk := by
  have hr := disk_norm_le x.val
  have hinc := mul_nonneg t.property.1 (sub_nonneg.mpr hr)
  refine ⟨⟨radialPlane t x, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
  · rw [radial_norm]
    have h := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hr)
    nlinarith
  · change innerRadius < ‖radialPlane t x‖
    rw [radial_norm]
    nlinarith [x.property]

@[simp] lemma radial_zero (x : OuterDisk) : radial 0 x = x := by
  apply Subtype.ext
  apply Subtype.ext
  simp [radial, radialPlane, radialScale]

lemma radial_one_norm (x : OuterDisk) : ‖(radial 1 x).val.val‖ = 1 := by
  change ‖radialPlane 1 x‖ = 1
  simp [radial_norm]

lemma radial_boundary (t : I) (x : OuterDisk) (hx : ‖x.val.val‖ = 1) : radial t x = x := by
  apply Subtype.ext
  apply Subtype.ext
  change radialScale t x • x.val.val = x.val.val
  simp [radialScale, hx]

lemma continuous_radial : Continuous (fun p : I × OuterDisk => radial p.1 p.2) := by
  have ht : Continuous (fun p : I × OuterDisk => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : I × OuterDisk => p.2.val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd
  have hc : Continuous (fun p : I × OuterDisk => radialScale p.1 p.2) :=
    (continuous_const.sub ht).add (ht.div hx.norm (fun p => (outer_norm_pos p.2).ne'))
  exact ((hc.smul hx).subtype_mk _).subtype_mk _

variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B)

/-- A genuine restricted-source homeomorphism, using a proved saturated-preimage identity. -/
def parameterSourceHomeomorph (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) :
    T ≃ₜ (quotientMap c ⁻¹' S) where
  toFun x := ⟨⟨x.val, hT x.property⟩, (h _).mpr x.property⟩
  invFun x := ⟨x.val.val, (h _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def parameterMap (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) : T → S :=
  (S.restrictPreimage (quotientMap c)) ∘ parameterSourceHomeomorph c T S hT h

@[simp] lemma parameterMap_value (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) (x : T) :
    (parameterMap c T S hT h x).val = c.characteristic x.val := rfl

variable [T2Space X]

lemma parameterMap_proper (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) :
    IsProperMap (parameterMap c T S hT h) :=
  ((quotientMap_proper c).restrictPreimage S).comp
    (parameterSourceHomeomorph c T S hT h).isProperMap

omit [T2Space X] in
lemma parameterMap_surjective (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) :
    Function.Surjective (parameterMap c T S hT h) :=
  ((quotientMap_surjective c).restrictPreimage S).comp
    (parameterSourceHomeomorph c T S hT h).surjective

/-- Quotient plus actual interior injectivity proves inverse continuity. -/
def interiorParameterHomeomorph (T : Set Plane) (S : Set X)
    (hT : T ⊆ ball 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) : T ≃ₜ S := by
  let hD : T ⊆ closedBall (0 : Plane) 1 := hT.trans ball_subset_closedBall
  have hp := parameterMap_proper c T S hD h
  have hq := hp.isClosedMap.isQuotientMap hp.continuous (parameterMap_surjective c T S hD h)
  have hi : Function.Injective (parameterMap c T S hD h) := by
    intro x y he
    exact Subtype.ext (c.interior_bijective.injOn (hT x.property) (hT y.property)
      (congrArg Subtype.val he))
  exact (Equiv.ofBijective (parameterMap c T S hD h) ⟨hi, hq.surjective⟩).toHomeomorph
    (fun _ => hq.isOpen_preimage)

def neighborhoodSourceHomeomorph : OuterDisk ≃ₜ quotientMap c ⁻¹' neighborhood c where
  toFun x := ⟨x.val, (quotient_mem_neighborhood c x.val).mpr x.property⟩
  invFun x := ⟨x.val, (quotient_mem_neighborhood c x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def neighborhoodParameterMap : OuterDisk → neighborhood c :=
  ((neighborhood c).restrictPreimage (quotientMap c)) ∘ neighborhoodSourceHomeomorph c

lemma neighborhoodParameterMap_proper : IsProperMap (neighborhoodParameterMap c) :=
  ((quotientMap_proper c).restrictPreimage _).comp (neighborhoodSourceHomeomorph c).isProperMap

omit [T2Space X] in
lemma neighborhoodParameterMap_surjective : Function.Surjective (neighborhoodParameterMap c) :=
  ((quotientMap_surjective c).restrictPreimage _).comp (neighborhoodSourceHomeomorph c).surjective

omit [T2Space X] in
@[simp] lemma neighborhoodParameterMap_value (p : OuterDisk) :
    (neighborhoodParameterMap c p).val = quotientMap c p.val := rfl

omit [T2Space X] in
lemma radial_fibers (t : I) {x y : OuterDisk}
    (he : neighborhoodParameterMap c x = neighborhoodParameterMap c y) :
    neighborhoodParameterMap c (radial t x) = neighborhoodParameterMap c (radial t y) := by
  have hq : quotientMap c x.val = quotientMap c y.val := congrArg Subtype.val he
  rcases quotient_fiber c hq with heq | ⟨hx, hy⟩
  · exact congrArg (fun p => neighborhoodParameterMap c (radial t p)) (Subtype.ext heq)
  · rw [radial_boundary t x hx, radial_boundary t y hy]
    exact he

def productQuotient : I × OuterDisk → I × neighborhood c :=
  Prod.map id (neighborhoodParameterMap c)

lemma productQuotient_proper : IsProperMap (productQuotient c) :=
  isProperMap_id.prodMap (neighborhoodParameterMap_proper c)

omit [T2Space X] in
lemma productQuotient_surjective : Function.Surjective (productQuotient c) :=
  Function.Surjective.prodMap Function.surjective_id (neighborhoodParameterMap_surjective c)

lemma productQuotient_quotient : IsQuotientMap (productQuotient c) :=
  (productQuotient_proper c).isClosedMap.isQuotientMap (productQuotient_proper c).continuous
    (productQuotient_surjective c)

def radialLift (p : I × OuterDisk) : neighborhood c :=
  neighborhoodParameterMap c (radial p.1 p.2)

omit [T2Space X] in
lemma radialLift_fibers {x y : I × OuterDisk} (he : productQuotient c x = productQuotient c y) :
    radialLift c x = radialLift c y := by
  have ht : x.1 = y.1 := congrArg (fun p : I × neighborhood c => p.1) he
  have hp : neighborhoodParameterMap c x.2 = neighborhoodParameterMap c y.2 :=
    congrArg (fun p : I × neighborhood c => p.2) he
  change neighborhoodParameterMap c (radial x.1 x.2) =
    neighborhoodParameterMap c (radial y.1 y.2)
  rw [ht]
  exact radial_fibers c y.1 hp

def radialHomotopy : I × neighborhood c → neighborhood c :=
  descend (productQuotient c) (productQuotient_surjective c) (radialLift c)
    (fun _ _ he => radialLift_fibers c he)

lemma continuous_radialHomotopy : Continuous (radialHomotopy c) :=
  continuous_descend _ (productQuotient_quotient c) _ _
    ((neighborhoodParameterMap_proper c).continuous.comp continuous_radial)

omit [T2Space X] in
lemma radialHomotopy_parameter (t : I) (p : OuterDisk) :
    radialHomotopy c (t, neighborhoodParameterMap c p) = neighborhoodParameterMap c (radial t p) :=
  descend_comp _ _ _ _ (t, p)

omit [T2Space X] in
@[simp] lemma radialHomotopy_zero (x : neighborhood c) : radialHomotopy c (0, x) = x := by
  obtain ⟨p, rfl⟩ := neighborhoodParameterMap_surjective c x
  rw [radialHomotopy_parameter, radial_zero]

omit [T2Space X] in
lemma radialHomotopy_one_mem_boundary (x : neighborhood c) : (radialHomotopy c (1, x)).val ∈ B := by
  obtain ⟨p, rfl⟩ := neighborhoodParameterMap_surjective c x
  rw [radialHomotopy_parameter, neighborhoodParameterMap_value, quotient_mem_boundary]
  exact radial_one_norm p

def boundaryInNeighborhood (x : B) : neighborhood c :=
  ⟨x.val, boundary_subset_neighborhood c x.property⟩

omit [T2Space X] in
lemma radialHomotopy_boundary (t : I) (x : B) :
    radialHomotopy c (t, boundaryInNeighborhood c x) = boundaryInNeighborhood c x := by
  obtain ⟨p, hp⟩ := neighborhoodParameterMap_surjective c (boundaryInNeighborhood c x)
  have he : quotientMap c p.val = x.val := congrArg Subtype.val hp
  have hb : quotientMap c p.val ∈ B := he ▸ x.property
  have hn := (quotient_mem_boundary c p.val).mp hb
  rw [← hp, radialHomotopy_parameter, radial_boundary t p hn]

def neighborhoodRetraction (x : neighborhood c) : B :=
  ⟨(radialHomotopy c (1, x)).val, radialHomotopy_one_mem_boundary c x⟩

lemma continuous_neighborhoodRetraction : Continuous (neighborhoodRetraction c) :=
  (continuous_subtype_val.comp ((continuous_radialHomotopy c).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

omit [T2Space X] in
lemma neighborhoodRetraction_boundary (x : B) :
    neighborhoodRetraction c (boundaryInNeighborhood c x) = x := by
  apply Subtype.ext
  change (radialHomotopy c (1, boundaryInNeighborhood c x)).val = x.val
  exact congrArg (fun p : neighborhood c => p.val) (radialHomotopy_boundary c 1 x)

/-- The inverse of this equivalence is the actual inclusion of the entire B, including seams. -/
def neighborhoodHomotopyEquiv : ContinuousMap.HomotopyEquiv (neighborhood c) B where
  toFun := ⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c⟩
  invFun := ⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨(show ContinuousMap.Homotopy (ContinuousMap.id (neighborhood c))
    ((⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩ : C(B, neighborhood c)).comp
      ⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c⟩) from
    { toFun := radialHomotopy c
      continuous_toFun := continuous_radialHomotopy c
      map_zero_left := radialHomotopy_zero c
      map_one_left := fun x => Subtype.ext rfl }).symm⟩
  right_inv := by
    have he : (⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c⟩ :
        C(neighborhood c, B)).comp
        ⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩ = ContinuousMap.id B := by
      apply ContinuousMap.ext
      intro x
      exact neighborhoodRetraction_boundary c x
    rw [he]


@[simp] lemma interiorParameterHomeomorph_value (T : Set Plane) (S : Set X)
    (hT : T ⊆ ball 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) (x : T) :
    (interiorParameterHomeomorph c T S hT h x).val = c.characteristic x.val := rfl

def openCellBallHomeomorph : ball (0 : Plane) outerRadius ≃ₜ openCell c :=
  interiorParameterHomeomorph c _ _ (ball_subset_ball radii.2.2.le) (fun x => by
    rw [quotient_mem_openCell]
    exact mem_ball_zero_iff.symm)

def overlapAnnulusHomeomorph : Annulus ≃ₜ ↥(neighborhood c ∩ openCell c) :=
  interiorParameterHomeomorph c {x | innerRadius < ‖x‖ ∧ ‖x‖ < outerRadius} _
    (fun _ hx => mem_ball_zero_iff.mpr (hx.2.trans radii.2.2)) (fun x => by
      change (quotientMap c x ∈ neighborhood c ∧ quotientMap c x ∈ openCell c) ↔ _
      rw [quotient_mem_neighborhood, quotient_mem_openCell]
      rfl)

omit [T2Space X] in
lemma annulus_norm_pos (x : Annulus) : 0 < ‖x.val‖ := radii.1.trans x.property.1

def annulusSphereHomeomorph : Annulus ≃ₜ Sphere × Ioo innerRadius outerRadius where
  toFun x := (⟨‖x.val‖⁻¹ • x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (annulus_norm_pos x)),
      inv_mul_cancel₀ (annulus_norm_pos x).ne'])⟩, ⟨‖x.val‖, x.property⟩)
  invFun p := ⟨p.2.val • p.1.val, by
    have he : ‖p.2.val • p.1.val‖ = p.2.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radii.1.trans p.2.property.1),
        mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    rw [he]
    exact p.2.property⟩
  left_inv x := by
    apply Subtype.ext
    change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val
    rw [smul_smul, mul_inv_cancel₀ (annulus_norm_pos x).ne', one_smul]
  right_inv p := by
    have he : ‖p.2.val • p.1.val‖ = p.2.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radii.1.trans p.2.property.1),
        mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖p.2.val • p.1.val‖⁻¹ • (p.2.val • p.1.val) = p.1.val
      rw [he, smul_smul, inv_mul_cancel₀ (radii.1.trans p.2.property.1).ne', one_smul]
    · exact Subtype.ext he
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (((continuous_subtype_val.norm).inv₀ (fun x => (annulus_norm_pos x).ne')).smul
        continuous_subtype_val).subtype_mk _
    · exact continuous_subtype_val.norm.subtype_mk _
  continuous_invFun := by fun_prop

def radiusIntervalHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (Ioo innerRadius outerRadius) Unit := by
  let : ContractibleSpace (Ioo innerRadius outerRadius) :=
    (convex_Ioo (𝕜 := ℝ) innerRadius outerRadius).contractibleSpace
      ⟨1 / 2, by norm_num [innerRadius, outerRadius]⟩
  exact Classical.choice (ContractibleSpace.hequiv_unit (Ioo innerRadius outerRadius))

def annulusHomotopyEquiv : ContinuousMap.HomotopyEquiv Annulus Sphere :=
  annulusSphereHomeomorph.toHomotopyEquiv |>.trans
    (((ContinuousMap.HomotopyEquiv.refl Sphere).prodCongr radiusIntervalHomotopyEquiv).trans
      (Homeomorph.prodUnique Sphere Unit).toHomotopyEquiv)

def openCellHomotopyEquiv : ContinuousMap.HomotopyEquiv (openCell c) Unit := by
  let : ContractibleSpace (ball (0 : Plane) outerRadius) :=
    (convex_ball (0 : Plane) outerRadius).contractibleSpace
      ⟨0, mem_ball_self (radii.1.trans radii.2.1)⟩
  exact (openCellBallHomeomorph c).symm.toHomotopyEquiv |>.trans
    (Classical.choice (ContractibleSpace.hequiv_unit (ball (0 : Plane) outerRadius)))

def overlapHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(neighborhood c ∩ openCell c) Sphere :=
  (overlapAnnulusHomeomorph c).symm.toHomotopyEquiv |>.trans annulusHomotopyEquiv

end WP.Topology.RationalSingleDisk
