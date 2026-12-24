import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionTrace
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses

/-! The genuine complete cyclic Green kernel is unchanged under
the literal conjugacy or orientation reversal of the primitive frame. -/

noncomputable section
set_option autoImplicit false

open Set WP.Geometry.HyperbolicModel FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- The two original lifted cyclic kernels use exactly conjugate
primitive periods, including when the chosen generator is reversed. -/
theorem original_cyclic_green_kernel_conjugate
    {Γ : Subgroup SL(2, ℝ)} (γ δ g : Γ)
    (h : δ = g * γ * g⁻¹ ∨ δ = g * γ⁻¹ * g⁻¹)
    (P : ℝ → ℂ) (x y : ℍ) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let K := Subgroup.zpowers (δ : SL(2, ℝ))
    orbitRegularizedGreenDifferenceKernel K P
      (OrbitSurface.projection K (g • x)) (OrbitSurface.projection K (g • y)) =
    orbitRegularizedGreenDifferenceKernel H P (OrbitSurface.projection H x)
      (OrbitSurface.projection H y) := by
  intro H K
  let B := (g : SL(2, ℝ))
  let F := (MulAut.conj B).toMonoidHom
  have hQ : H.map F = K := by
    change (Subgroup.zpowers (γ : SL(2, ℝ))).map F = _
    rw [MonoidHom.map_zpowers]
    rcases h with h | h
    · change Subgroup.zpowers (B * (γ : SL(2, ℝ)) * B⁻¹) = _
      rw [show B * (γ : SL(2, ℝ)) * B⁻¹ = (δ : SL(2, ℝ)) from
        congrArg Subtype.val h.symm]
    · change Subgroup.zpowers (B * (γ : SL(2, ℝ)) * B⁻¹) = _
      have he : (B * (γ : SL(2, ℝ)) * B⁻¹)⁻¹ = (δ : SL(2, ℝ)) := calc
        _ = B * (γ : SL(2, ℝ))⁻¹ * B⁻¹ := by group
        _ = _ := congrArg Subtype.val h.symm
      calc
        _ = Subgroup.zpowers ((B * (γ : SL(2, ℝ)) * B⁻¹)⁻¹) :=
          Subgroup.zpowers_inv.symm
        _ = K := congrArg Subgroup.zpowers he
  let e : H ≃* K :=
    ((MulAut.conj B).subgroupMap H).trans (MulEquiv.subgroupCongr hQ)
  have he (a : H) : (e a : SL(2, ℝ)) = B * (a : SL(2, ℝ)) * B⁻¹ := rfl
  rw [orbit_regularized_green_difference_projection,orbit_regularized_green_difference_projection,
    ← e.toEquiv.tsum_eq]
  apply tsum_congr
  intro a
  apply congrArg P
  change dist (B • x) ((e a : SL(2, ℝ)) • (B • y)) = dist x (a • y)
  rw [he]
  simp only [mul_smul,inv_smul_smul,(isometry_smul ℍ B).dist_eq]
  rfl

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
/-- The initial complex diagonal in an embedded actual end is its
complete cyclic model evaluated at one physical lift. -/
theorem original_localized_cyclic_green_diagonal_at_embedded_lift
    (γ : Γ) (V : Set ℍ)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y)
    (hSat : ∀ h : Subgroup.zpowers γ, ∀ x, h • x ∈ V ↔ x ∈ V)
    (χQ : OrbitSurface Γ → ℝ) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0)) (z : ℍ) :
    let χ := actualGreenEndCutoffLift V χQ
    let P := originalInitialGreenDifferenceProfile r w c
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let D := originalLocalizedCyclicGreenDiagonal γ P χ z
    (∀ x ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      D = ((χQ (OrbitSurface.projection Γ z))^2 : ℝ) *
        orbitRegularizedGreenDifferenceKernel K P (OrbitSurface.projection K x)
          (OrbitSurface.projection K x)) ∧
    (OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → D = 0) := by
  intro χ P K D
  let H := Subgroup.zpowers γ
  let J (x : ℍ) := orbitRegularizedGreenDifferenceKernel K P (OrbitSurface.projection K x)
    (OrbitSurface.projection K x)
  have hOff (x : ℍ) (hx : x ∉ V) : χ x = 0 := indicator_of_notMem hx _
  have hOn (x : ℍ) (hx : x ∈ V) : χ x = χQ (OrbitSurface.projection Γ x) :=
    indicator_of_mem hx _
  have hχ (h : H) (x : ℍ) : χ (h • x) = χ x := by
    by_cases hx : x ∈ V
    · rw [hOn _ ((hSat h x).mpr hx),hOn _ hx]
      exact congrArg χQ (OrbitSurface.projection_smul Γ (h : Γ) x)
    · rw [hOff _ (fun hy => hx ((hSat h x).mp hy)),hOff _ hx]
  have hJ (h : H) (x : ℍ) : J (h • x) = J x := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    let b : K := ⟨((h : Γ) : SL(2, ℝ)),by
      rw [← hn,Subgroup.coe_zpow]
      exact K.zpow_mem (Subgroup.mem_zpowers (γ : SL(2, ℝ))) n⟩
    have he : OrbitSurface.projection K (h • x) = OrbitSurface.projection K x :=
      OrbitSurface.projection_smul K b x
    dsimp only [J]
    rw [he]
  have hReal (x : ℍ) : Complex.ofReal (J x).re = J x :=
    original_regularized_green_diagonal_ofReal K r w hr hw c x hCont
  have hD : D = Complex.ofReal (actualCyclicScalarPeriodization H
      (fun y => χ y ^ 2 * (J y).re) z) := by
    change (∑' q : Γ ⧸ H, ((χ (q.out⁻¹ • z))^2 : ℝ) * J (q.out⁻¹ • z)) = _
    rw [actualCyclicScalarPeriodization,Complex.ofReal_tsum]
    apply tsum_congr
    intro q
    rw [Complex.ofReal_mul,hReal]
  have hRead := actual_embedded_cyclic_cutout_readout H V hFibre
    χ (fun y => (J y).re) hOff hχ (fun h y => congrArg Complex.re (hJ h y)) z
  refine ⟨fun x hx he => ?_,fun hn => ?_⟩
  · rw [hD,hRead.1 x hx he,Complex.ofReal_mul,hReal,hOn x hx,he]
  · rw [hD,hRead.2 hn,Complex.ofReal_zero]

/-- The original cusp displacement region supplies the literal
embedded lift of its complete cyclic model. -/
theorem original_localized_cyclic_green_diagonal_at_cusp
    (γ : primitiveParabolics Γ) (ε : ℝ) (hε : ε ≤ 1 / 4)
    (χQ : OrbitSurface Γ → ℝ) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0)) (z : ℍ) :
    let V := displacementRegion γ.val ε
    let χ := actualGreenEndCutoffLift V χQ
    let P := originalInitialGreenDifferenceProfile r w c
    let K := Subgroup.zpowers (γ.val : SL(2, ℝ))
    let D := originalLocalizedCyclicGreenDiagonal γ.val P χ z
    (∀ x ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      D = ((χQ (OrbitSurface.projection Γ z))^2 : ℝ) *
        orbitRegularizedGreenDifferenceKernel K P (OrbitSurface.projection K x)
          (OrbitSurface.projection K x)) ∧
    (OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → D = 0) := by
  intro V χ P K D
  have hSat (h : Subgroup.zpowers γ.val) (x : ℍ) : h • x ∈ V ↔ x ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Γ) : SL(2, ℝ)) • x ∈ displacementRegion γ.val ε ↔ _
    rw [← hn,Subgroup.coe_zpow]
    exact zpow_mem_displacementRegion γ.val ε n x
  exact original_localized_cyclic_green_diagonal_at_embedded_lift γ.val V
    (original_parabolic_displacement_cutout_fibres γ.val γ.property ε hε) hSat
    χQ r w hr hw c hCont z

/-- The selected canonical cusp model and the smoothly marked original
primitive produce the identical cutout trace on the original quotient. -/
theorem original_localized_cyclic_green_diagonal_cusp_class
    (γ δ : primitiveParabolics Γ)
    (hClass : (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) δ)
    (ε : ℝ) (hε : ε ≤ 1 / 4) (χQ : OrbitSurface Γ → ℝ)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (originalInitialGreenDifferenceProfile r w c) (Ici 0)) (z : ℍ) :
    let V := displacementRegion γ.val ε
    let W := displacementRegion δ.val ε
    let P := originalInitialGreenDifferenceProfile r w c
    originalLocalizedCyclicGreenDiagonal γ.val P (actualGreenEndCutoffLift V χQ) z =
      originalLocalizedCyclicGreenDiagonal δ.val P (actualGreenEndCutoffLift W χQ) z := by
  intro V W P
  obtain ⟨g,hg⟩ := (parabolicCuspClass_eq_iff Γ γ δ).mp hClass
  let B := (g : SL(2, ℝ))
  have hSL : (δ.val : SL(2, ℝ)) = B * (γ.val : SL(2, ℝ)) * B⁻¹ ∨
      (δ.val : SL(2, ℝ)) = B * (γ.val : SL(2, ℝ))⁻¹ * B⁻¹ := by
    rcases hg with he | he
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (congrArg Subtype.val he)
  have hProj : OrbitSurface.projection Γ '' W = OrbitSurface.projection Γ '' V := by
    rcases hg with he | he
    · change OrbitSurface.projection Γ '' displacementRegion δ.val ε = _
      rw [he]
      exact projected_displacementRegion_conjugate Γ g γ.val ε
    · change OrbitSurface.projection Γ '' displacementRegion δ.val ε = _
      rw [he,projected_displacementRegion_conjugate Γ g γ.val⁻¹ ε]
      change OrbitSurface.projection Γ '' displacementRegion (γ.val : SL(2, ℝ))⁻¹ ε = _
      rw [displacementRegion_inv]
  have hL := original_localized_cyclic_green_diagonal_at_cusp γ ε hε χQ r w hr hw c hCont z
  have hR := original_localized_cyclic_green_diagonal_at_cusp δ ε hε χQ r w hr hw c hCont z
  by_cases hz : OrbitSurface.projection Γ z ∈ OrbitSurface.projection Γ '' V
  · obtain ⟨x,hx,hxz⟩ := hz
    have hy : g • x ∈ W := displacementRegion_conjugator (γ.val : SL(2, ℝ))
      (δ.val : SL(2, ℝ)) (g : SL(2, ℝ)) ε hSL x hx
    have hyz : OrbitSurface.projection Γ (g • x) = OrbitSurface.projection Γ z :=
      (OrbitSurface.projection_smul Γ g x).trans hxz
    rw [hL.1 x hx hxz,hR.1 (g • x) hy hyz,
      original_cyclic_green_kernel_conjugate γ.val δ.val g hg P x x]
  · rw [hL.2 hz,hR.2 (hProj.symm ▸ hz)]

end WP.V5.Spectral.SchulzeExact
