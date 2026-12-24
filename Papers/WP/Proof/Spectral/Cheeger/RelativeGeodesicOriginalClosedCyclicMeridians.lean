import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCyclicPolar
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiReturnCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalAngularMeridian

/-! The physical meridians are closed embedded lines in the actual cyclic
quotient, with contact tests in the original real angular coordinates. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem radial_line_isClosedEmbedding {X : Type*} [TopologicalSpace X] [T1Space X]
    (h : ℝ ≃ₜ ℝ) (x : X) : IsClosedEmbedding (fun t : ℝ => (h t,x)) := by
  have hF : Continuous (fun t : ℝ => (h t,x)) := h.continuous.prodMk continuous_const
  have hInv : LeftInverse (fun p : ℝ × X => h.symm p.1) (fun t : ℝ => (h t,x)) :=
    fun t => h.symm_apply_apply t
  have hI := hInv.isEmbedding (h.symm.continuous.comp continuous_fst) hF
  have hRange : range (fun t : ℝ => (h t,x)) = Prod.snd ⁻¹' ({x} : Set X) := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      rfl
    · intro hp
      exact ⟨h.symm p.1,Prod.ext (h.apply_symm_apply _) hp.symm⟩
  exact ⟨hI,hRange.symm ▸ isClosed_singleton.preimage continuous_snd⟩

private theorem cyclic_angle_eq_iff (L x y : ℝ) :
    (x : AddCircle L) = (y : AddCircle L) ↔ ∃ n : ℤ, x = y+(n:ℝ)*L := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n,hn⟩
    simp only [zsmul_eq_mul] at hn
    exact ⟨n,by linarith⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [zsmul_eq_mul]; linarith⟩

private def fermiCyclicPhysicalCoordinates (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) :
    OrbitSurface (Subgroup.zpowers γ) ≃ₜ ℝ × AddCircle (translationLength γ) :=
  ((original_fermi_polar_chart γ hγ false).trans
    (cylinderPuncture (translationLength γ) (translationLength_pos γ hγ).ne').symm)

private theorem fermiCyclicPhysicalCoordinates_point (γ : SL(2, ℝ))
    (hγ : 2 < |Matrix.trace γ.val|) (r s : ℝ) :
    fermiCyclicPhysicalCoordinates γ hγ
      (OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) =
        (r,(s : AddCircle (translationLength γ))) := by
  let L := translationLength γ
  let H := cylinderPuncture L (translationLength_pos γ hγ).ne'
  apply H.injective
  change H (H.symm (original_fermi_polar_chart γ hγ false _)) = H (r,(s : AddCircle L))
  rw [H.apply_symm_apply]
  apply Subtype.ext
  exact original_fermi_polar_chart_point γ hγ false r s

/-- The actual fixed-angle Fermi meridian is a closed embedded line in
the original hyperbolic cyclic quotient. -/
theorem actual_fermi_cyclic_meridian_isClosedEmbedding
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s : ℝ) :
    IsClosedEmbedding (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
      (conjugator γ hγ • fermiPoint r s)) := by
  let h := fermiCyclicPhysicalCoordinates γ hγ
  have hLine := radial_line_isClosedEmbedding (Homeomorph.refl ℝ) (s : AddCircle (translationLength γ))
  convert h.symm.isClosedEmbedding.comp hLine using 1
  funext r
  change _ = h.symm (r,(s : AddCircle (translationLength γ)))
  rw [← fermiCyclicPhysicalCoordinates_point γ hγ r s]
  exact (h.symm_apply_apply _).symm

/-- Detect an actual hyperbolic cyclic meridian contact on the literal
original lifted point using its angle and the original deck period. -/
theorem actual_fermi_cyclic_meridian_mem_iff (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    (s : ℝ) (z : ℍ) :
    OrbitSurface.projection (Subgroup.zpowers γ) z ∈ range (fun r : ℝ =>
      OrbitSurface.projection (Subgroup.zpowers γ) (conjugator γ hγ • fermiPoint r s)) ↔
    ∃ n : ℤ, (originalFermiSecantChart (conjugator γ hγ) z).re = s+(n:ℝ)*translationLength γ := by
  let P := conjugator γ hγ
  let e := originalFermiSecantChart P
  let L := translationLength γ
  let p := OrbitSurface.projection (Subgroup.zpowers γ)
  let h := fermiCyclicPhysicalCoordinates γ hγ
  have hz : z = P • fermiPoint (e z).im (e z).re := by
    apply e.injective
    rw [originalFermiSecantChart_point]
  have hzCoord : h (p z) = ((e z).im,((e z).re : AddCircle L)) := by
    calc
      h (p z) = h (p (P • fermiPoint (e z).im (e z).re)) := congrArg (h ∘ p) hz
      _ = _ := fermiCyclicPhysicalCoordinates_point γ hγ _ _
  rw [←cyclic_angle_eq_iff]
  constructor
  · rintro ⟨r,hr⟩
    have he := (fermiCyclicPhysicalCoordinates_point γ hγ r s).symm.trans ((congrArg h hr).trans hzCoord)
    exact (congrArg Prod.snd he).symm
  · intro he
    refine ⟨(e z).im,h.injective ?_⟩
    rw [hzCoord]
    exact (fermiCyclicPhysicalCoordinates_point γ hγ _ _).trans (Prod.ext rfl he.symm)

/-- The physical cusp meridian with the original horizontal coordinate
is a closed embedded line in the actual parabolic cyclic quotient. -/
theorem actual_cusp_cyclic_meridian_isClosedEmbedding
    (γ P : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) (ell s : ℝ) :
    IsClosedEmbedding (fun r : ℝ => OrbitSurface.projection (Subgroup.zpowers γ)
      (P • ambientCuspUpper ell (r,s))) := by
  let h := (parabolicQuotientHomeomorph P γ L hForm).trans (Homeomorph.prodComm (AddCircle L) ℝ)
  let reflect : ℝ ≃ₜ ℝ :=
    { toFun := fun r => ell-r
      invFun := fun r => ell-r
      left_inv := fun r => sub_sub_cancel _ _
      right_inv := fun r => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  have hLine := radial_line_isClosedEmbedding reflect (s : AddCircle L)
  convert h.symm.isClosedEmbedding.comp hLine using 1
  funext r
  apply h.injective
  change h (OrbitSurface.projection (Subgroup.zpowers γ) (P • ambientCuspUpper ell (r,s))) =
    h (h.symm (ell-r,(s : AddCircle L)))
  rw [h.apply_symm_apply]
  change (((cuspCoordinates P (P • ambientCuspUpper ell (r,s))).2),
    ((cuspCoordinates P (P • ambientCuspUpper ell (r,s))).1 : AddCircle L)) = _
  simp [cuspCoordinates,horizontalCoordinates,Real.log_exp]

/-- Integer translations of the literal original Fermi lift add exactly
the chosen deck period to the physical angular coordinate. -/
theorem original_fermi_secant_chart_deck_zpow
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (z : ℍ) (n : ℤ) :
    let P := conjugator γ hγ
    let e := originalFermiSecantChart P
    e (γ^n • z) = e z + (n : ℂ)*(translationLength γ : ℂ) := by
  let P := conjugator γ hγ
  let e := originalFermiSecantChart P
  let L := (translationLength γ : ℂ)
  change e (γ^n • z) = e z+(n : ℂ)*L
  have hStep (w : ℍ) : e (γ • w) = e w+L := by
    have hw : w = P • fermiPoint (e w).im (e w).re := by
      apply e.injective
      rw [originalFermiSecantChart_point]
    calc
      e (γ • w) = e (γ • (P • fermiPoint (e w).im (e w).re)) := congrArg (fun w : ℍ => e (γ • w)) hw
      _ = e (P • fermiPoint (e w).im ((e w).re+translationLength γ)) := by
        rw [fermiPoint_deck_angular_step γ hγ]
      _ = e w+L := by rw [originalFermiSecantChart_point]; apply Complex.ext <;> simp [L]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1,zpow_add,zpow_one,mul_smul,hStep,ih]
    push_cast
    ring
  | pred n ih =>
    have he := hStep (γ ^ (-(n : ℤ)-1) • z)
    rw [←mul_smul,←zpow_one_add,show 1+(-(n:ℤ)-1)= -(n:ℤ) by omega,ih] at he
    push_cast at he ⊢
    linear_combination -he


end WP.Spectral.RelativeGeodesic
