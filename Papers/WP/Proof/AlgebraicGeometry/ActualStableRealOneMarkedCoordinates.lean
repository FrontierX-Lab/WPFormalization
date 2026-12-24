import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedAtlas

/-! Global complex coordinates on the normalized coefficient lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

def affineIso : X₁ ≅ Space 1 :=
  Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toCommRingCatIso.op

theorem affineIso_over :
    affineIso.hom ≫ scalar 1 = actualOnePointNormalizedChartGround := by
  change Spec.map (CommRingCat.ofHom
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom) ≫ scalar 1 = _
  rw [scalar, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).commutes

def atPoint (x : Model 1) : Point X₁ :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0)))

theorem atPoint_affineIso (x : Model 1) :
    atPoint x ≫ affineIso.hom = param x := by
  change atPoint x ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom) = _
  rw [atPoint, param, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun f =>
    MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id ℂ) (a := x) (f := f)

theorem atPoint_analytic (x : Model 1) : AnalyticPoints atPoint x := by
  have e : atPoint = fun y => param y ≫ affineIso.inv :=
    funext fun y => by rw [← atPoint_affineIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (param_analytic x).comp _

def coordinates : LocalChart (𝟙 X₁ ≫ actualOnePointNormalizedChartGround) 1 where
  projection := affineIso.hom
  etale := inferInstance
  base := by rw [Category.id_comp, affineIso_over]
  point := atPoint
  domain := Set.univ
  isOpen := isOpen_univ
  analytic := fun z _ => atPoint_analytic z
  section_eq := fun z _ => atPoint_affineIso z

theorem atPoint_read (p : Point X₁) (hp : p ≫ actualOnePointNormalizedChartGround = 𝟙 _) :
    atPoint (coordinates.read p) = p := by
  apply (cancel_mono affineIso.hom).mp
  rw [atPoint_affineIso]
  exact param_coord (by rw [Category.assoc, coordinates.base, Category.id_comp, hp])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
