import Papers.WP.Proof.Geometry.HyperbolicDisplacementCompact
import Papers.WP.Proof.Geometry.ActualShortCorePacking

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicCompactCore
open HyperbolicModel PrimitiveAxisBridge Axial Classification

/-- The original SL representative of the already constructed raw actual axis. -/
def classDeck (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (c : Classes.Primitive Γ) : Γ :=
  (deckEquiv Γ).symm (Classes.representative Γ c).deck

theorem classDeck_hyperbolic (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) : 2 < |Matrix.trace (classDeck Γ c : SL(2, ℝ)).val| :=
  representedAxis_hyperbolic Γ _ _ ((deckEquiv Γ).apply_symm_apply _).symm

/-- Actual closed displacement sublevels in the original quotient. -/
def closedDisplacementImage (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (R : ℝ) : Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) ≤ R}

theorem closedDisplacementImage_inv (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (R : ℝ) :
    closedDisplacementImage Γ γ⁻¹ R = closedDisplacementImage Γ γ R := by
  unfold closedDisplacementImage
  congr 1
  ext z
  have hd : dist z ((γ : SL(2, ℝ))⁻¹ • z) = dist z ((γ : SL(2, ℝ)) • z) := by
    calc
      _ = dist ((γ : SL(2, ℝ)) • z)
          ((γ : SL(2, ℝ)) • ((γ : SL(2, ℝ))⁻¹ • z)) :=
        ((isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq _ _).symm
      _ = _ := by rw [smul_inv_smul,dist_comm]
  change dist z ((γ : SL(2, ℝ))⁻¹ • z) ≤ R ↔ dist z ((γ : SL(2, ℝ)) • z) ≤ R
  rw [hd]

theorem closedDisplacementImage_conjugate (Γ : Subgroup SL(2, ℝ)) (a b : Γ) (R : ℝ) :
    closedDisplacementImage Γ (a * b * a⁻¹) R = closedDisplacementImage Γ b R := by
  have himage : {z : ℍ | dist z (((a * b * a⁻¹ : Γ) : SL(2, ℝ)) • z) ≤ R} =
      (fun z : ℍ => (a : SL(2, ℝ)) • z) ''
        {z : ℍ | dist z ((b : SL(2, ℝ)) • z) ≤ R} := by
    ext z
    constructor
    · intro hz
      refine ⟨(a : SL(2, ℝ))⁻¹ • z, ?_, smul_inv_smul _ _⟩
      have hd := (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq
        ((a : SL(2, ℝ))⁻¹ • z) ((b : SL(2, ℝ)) • ((a : SL(2, ℝ))⁻¹ • z))
      simp only [smul_inv_smul] at hd
      change dist _ _ ≤ R
      rw [← hd]
      change dist z (((a : SL(2, ℝ)) * (b : SL(2, ℝ)) *
        (a : SL(2, ℝ))⁻¹) • z) ≤ R at hz
      simpa only [mul_smul] using hz
    · rintro ⟨w,hw,rfl⟩
      change dist ((a : SL(2, ℝ)) • w)
        (((a : SL(2, ℝ)) * (b : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹) •
          ((a : SL(2, ℝ)) • w)) ≤ R
      simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
      exact hw
  unfold closedDisplacementImage
  rw [himage,Set.image_image]
  congr 1
  funext z
  exact OrbitSurface.projection_smul Γ a z

/-- Compact projected sublevels attached to each actual primitive class. -/
def classDisplacementImage (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (R : ℝ) : Set (OrbitSurface Γ) :=
  closedDisplacementImage Γ (classDeck Γ c) R

theorem isCompact_classDisplacementImage (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (R : ℝ) : IsCompact (classDisplacementImage Γ c R) :=
  isCompact_projected_hyperbolic_displacement Γ (classDeck Γ c) (classDeck_hyperbolic Γ c) R

/-- The compact displacement image is independent of the chosen raw axis
representative, with actual conjugation and inversion accounted for. -/
theorem classDisplacementImage_classOf (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (u : PrimitiveAxis (DeckGroup Γ) univ) (γ : Γ) (hdeck : u.deck = deckEquiv Γ γ) (R : ℝ) :
    classDisplacementImage Γ (Classes.classOf Γ u) R = closedDisplacementImage Γ γ R := by
  have hrel := Classes.relation_symm Γ
    ((Classes.class_eq_iff Γ _ _).mp (Classes.class_representative Γ (Classes.classOf Γ u)))
  obtain ⟨b,h | h⟩ := conjugateOrInverse_pullback Γ hrel
  · have heq : classDeck Γ (Classes.classOf Γ u) = b * γ * b⁻¹ := by
      simpa only [classDeck,hdeck,MulEquiv.symm_apply_apply] using h
    change closedDisplacementImage Γ (classDeck Γ (Classes.classOf Γ u)) R = _
    rw [heq,closedDisplacementImage_conjugate]
  · have heq : classDeck Γ (Classes.classOf Γ u) = b * γ⁻¹ * b⁻¹ := by
      simpa only [classDeck,hdeck,MulEquiv.symm_apply_apply] using h
    change closedDisplacementImage Γ (classDeck Γ (Classes.classOf Γ u)) R = _
    rw [heq,closedDisplacementImage_conjugate,closedDisplacementImage_inv]

end WP.Geometry.HyperbolicCompactCore
