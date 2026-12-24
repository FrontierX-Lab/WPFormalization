import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityChart

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization

namespace WP.Geometry.ProjectiveLineSheaf
open ProjectiveNodeComponents

variable (K : Type) [CommRing K]

abbrev line := projectiveLine K
abbrev U (i : Fin 2) : (line K).Opens := Proj.basicOpen (lineGrading K) (MvPolynomial.X i)
abbrev overlap : (line K).Opens := U K 0 ⊓ U K 1

theorem U_cover : U K 0 ⊔ U K 1 = ⊤ := by
  apply top_unique
  intro p _
  change p ∈ U K 0 ∨ p ∈ U K 1
  exact ProjectiveBranchCover.line_basicOpen_cover K p

/-- The actual regular homogeneous ratio X_j/X_i on the original D(X_i). -/
def coordinateSection (i j : Fin 2) : Γ(line K, U K i) :=
  ProjectiveSpectrum.Proj.awayToSection (lineGrading K) (MvPolynomial.X i)
    (Away.mk (lineGrading K) (MvPolynomial.isHomogeneous_X K i) 1 (MvPolynomial.X j)
      (by simpa using MvPolynomial.isHomogeneous_X K j))

def u : Γ(line K, overlap K) :=
  (line K).presheaf.map (homOfLE inf_le_right).op (coordinateSection K 1 0)

def v : Γ(line K, overlap K) :=
  (line K).presheaf.map (homOfLE inf_le_left).op (coordinateSection K 0 1)

/-- The multiplication identity is in the ACTUAL ring of regular sections. -/
theorem u_mul_v : u K * v K = 1 := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  let : p.1.asHomogeneousIdeal.toIdeal.IsPrime := p.1.isPrime
  have hp0 : MvPolynomial.X (0 : Fin 2) ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    p.property.1
  have hp1 : MvPolynomial.X (1 : Fin 2) ∈ p.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    p.property.2
  dsimp [u, v, coordinateSection]
  erw [Proj.mul_apply, Proj.one_apply]
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  erw [Proj.res_apply, Proj.res_apply]
  erw [ProjectiveSpectrum.Proj.awayToSection_apply,
    ProjectiveSpectrum.Proj.awayToSection_apply]
  erw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  erw [Localization.mk_eq_mk', Localization.mk_eq_mk',
    IsLocalization.map_mk', IsLocalization.map_mk']
  simp only [RingHom.id_apply]
  convert! IsLocalization.mk'_mul_mk'_eq_one
    (S := Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl) ⟨_, hp0⟩ ⟨_, hp1⟩ using 1
  simp only [pow_one]
  rfl

theorem v_mul_u : v K * u K = 1 := by rw [mul_comm, u_mul_v]

/-- A genuine unit of Γ(U01,O), with the original opposite ratio as inverse. -/
def overlapUnit : Γ(line K, overlap K)ˣ where
  val := u K
  inv := v K
  val_inv := u_mul_v K
  inv_val := v_mul_u K

@[simp] theorem overlapUnit_val : (overlapUnit K).val = u K := rfl
@[simp] theorem overlapUnit_inv : (overlapUnit K).inv = v K := rfl

/-- Every restriction is still an actual structure-sheaf unit with the same two ratios. -/
def restrictedUnit (W : (line K).Opens) (hW : W ≤ overlap K) : Γ(line K, W)ˣ :=
  Units.map ((line K).presheaf.map (homOfLE hW).op).hom (overlapUnit K)

@[simp] theorem restrictedUnit_val (W : (line K).Opens) (hW : W ≤ overlap K) :
    (restrictedUnit K W hW).val =
      (line K).presheaf.map (homOfLE hW).op (u K) := rfl

@[simp] theorem restrictedUnit_inv (W : (line K).Opens) (hW : W ≤ overlap K) :
    (restrictedUnit K W hW).inv =
      (line K).presheaf.map (homOfLE hW).op (v K) := rfl

theorem restrictedUnit_restrict (W V : (line K).Opens) (hV : V ≤ W) (hW : W ≤ overlap K) :
    Units.map ((line K).presheaf.map (homOfLE hV).op).hom (restrictedUnit K W hW) =
      restrictedUnit K V (hV.trans hW) := by
  apply Units.ext
  change (line K).presheaf.map (homOfLE hV).op
      ((line K).presheaf.map (homOfLE hW).op (u K)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

end WP.Geometry.ProjectiveLineSheaf
