import Papers.WP.Proof.Local.ClusterBoundaries.GlobalCut

/-! Exact physical minimum-displacement loci under actual PSL inversion and
conjugation. This retains based positions; trace equality alone is not used
to manufacture a common translate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier

theorem axisSet_inv (g : PSL2) : axisSet g⁻¹ = axisSet g := by
  have he (z : ℍ) : dist z (g⁻¹ • z) = dist z (g • z) := by
    calc
      _ = dist (g • z) (g • (g⁻¹ • z)) := ((isometry_smul ℍ g).dist_eq _ _).symm
      _ = dist (g • z) z := by rw [smul_inv_smul]
      _ = _ := dist_comm _ _
  simp only [axisSet, he]

theorem axisSet_conjugate (g b : PSL2) :
    axisSet (b*g*b⁻¹) = (fun z : ℍ => b • z) '' axisSet g := by
  have hd (z : ℍ) : dist (b • z) ((b*g*b⁻¹) • (b • z)) = dist z (g • z) := by
    simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ b).dist_eq]
  have hr : range (fun x : ℍ => dist x ((b*g*b⁻¹) • x)) = range (fun x : ℍ => dist x (g • x)) := by
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨b⁻¹ • x, ?_⟩
      have he := hd (b⁻¹ • x)
      simpa only [smul_inv_smul] using he.symm
    · rintro ⟨x, rfl⟩
      exact ⟨b • x, hd x⟩
  ext x
  obtain ⟨z, rfl⟩ := (MulAction.toPerm b : Equiv.Perm ℍ).surjective x
  constructor
  · intro hx
    refine ⟨z, ?_, rfl⟩
    change dist (b • z) ((b*g*b⁻¹) • (b • z)) = sInf _ at hx
    change dist z (g • z) = sInf _
    rwa [hd, hr] at hx
  · rintro ⟨y, hy, he⟩
    have hyz : y = z := (isometry_smul ℍ b).injective he
    subst y
    change dist (b • z) ((b*g*b⁻¹) • (b • z)) = sInf _
    rw [hd, hr]
    exact hy

theorem conjugateOrInverse_axisSet (Gamma : SurfaceGroup) (a b : PSLAxis Gamma)
    (hab : pslConjugateOrInverse a.deck b.deck) :
    ∃ g : Deck Gamma, axisSet (b.deck : PSL2) = (fun z : ℍ => (g : PSL2) • z) '' axisSet (a.deck : PSL2) := by
  obtain ⟨g, hg | hg⟩ := hab
  · refine ⟨g, ?_⟩
    rw [hg]
    exact axisSet_conjugate _ _
  · refine ⟨g, ?_⟩
    rw [hg]
    change axisSet ((g : PSL2)*(a.deck : PSL2)⁻¹*(g : PSL2)⁻¹) = _
    rw [axisSet_conjugate, axisSet_inv]

end WP.V5.Local.FullWordCut
