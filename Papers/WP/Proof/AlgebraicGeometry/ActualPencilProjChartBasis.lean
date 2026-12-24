import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameAwayBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBasis
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! Dehomogenized ratios of the frame on an actual projective chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module HomogeneousLocalization AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad.Frame

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A} [GradedAlgebra G]
    {s t : A} (B : Frame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1)

abbrev localScalar (G : ℕ → Submodule K A) [GradedAlgebra G] (t : A) :=
  (fromZeroRingHom G (Submonoid.powers t)).comp (algebraMap K (G 0))

local instance : Algebra K (Away G t) := (localScalar G t).toAlgebra

include ht in
theorem awayToSection_ground :
    CommRingCat.ofHom (localScalar G t) ≫ Proj.awayToSection G t =
      affineGroundConstants (gradedProjToCoefficients G) (Proj.basicOpen G t) := by
  let V := Proj.basicOpen G t
  let e := Proj.basicOpenIsoSpec G t ht (by decide)
  let c := CommRingCat.ofHom (localScalar G t)
  let q := gradedProjToCoefficients G
  have hι : V.ι ≫ q = e.hom ≫ Spec.map c := by
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    change Proj.awayι G t ht (by decide) ≫ gradedProjToCoefficients G = _
    rw [gradedProjToCoefficients, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have htop : V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hlocal : affineGroundConstants q V ≫ V.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (V.ι ≫ q).appTop := by
    rw [affineGroundConstants, Category.assoc, ← htop, Scheme.Hom.appLE_comp_appLE]
    rfl
  apply (cancel_mono V.topIso.inv).mp
  rw [hlocal, hι, Scheme.Hom.comp_appTop, ← Category.assoc]
  have hc : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Spec.map c).appTop =
      c ≫ (Scheme.ΓSpecIso (CommRingCat.of (Away G t))).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (Away G t))).hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hc, Category.assoc]
  change c ≫ Proj.awayToSection G t ≫ V.topIso.inv =
    c ≫ (Scheme.ΓSpecIso (CommRingCat.of (Away G t))).inv ≫ (Proj.basicOpenToSpec G t).app ⊤
  rw [Proj.basicOpenToSpec_app_top, Iso.inv_hom_id_assoc]

/-- Over the original ground map, the actual sections vᵢ/tᵈⁱ times
the powers of s/t form a basis on the full affine open. -/
theorem chart_basis :
    PencilLift.ChartBasis (gradedProjToCoefficients G)
      (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs)))
      (fun i => Proj.awayToSection G t (Away.mk G ht (d i) (B.v i) (by simpa using B.mem i))) := by
  let V := Proj.basicOpen G t
  let q := gradedProjToCoefficients G
  let : Algebra K Γ(Proj G, V) := (affineGroundConstants q V).hom.toAlgebra
  let h := Proj.awayToSection G t
  let l : Away G t →ₗ[K] Γ(Proj G, V) := {
    toFun := fun a => h a
    map_add' := fun a b => map_add h.hom a b
    map_smul' := fun r a => by
      rw [RingHom.id_apply]
      change h (localScalar G t r * a) = (affineGroundConstants q V r) * h a
      rw [map_mul]
      exact congrArg (fun α : CommRingCat.of K ⟶ Γ(Proj G, V) => α r * h a)
        (awayToSection_ground ht) }
  let e := LinearEquiv.ofBijective l
    (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway G t ht (by decide)).hom)
  obtain ⟨b, hb⟩ := B.away_basis hs ht
  refine ⟨b.map e, ?_⟩
  intro i n
  rw [Basis.map_apply, hb]
  change h (_ * _ ^ n) = _
  rw [map_mul, map_pow]

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad.Frame
