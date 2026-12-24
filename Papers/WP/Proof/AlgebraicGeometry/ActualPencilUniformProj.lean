import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniformFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! Affine power bases on the actual relative Proj over arbitrary coefficient
rings, in the order U = D(s) and V = D(t). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousLocalization WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad.UniformFrame

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [CommRing K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A} [GradedAlgebra G]
    {s t : A} (B : UniformFrame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1)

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

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad.UniformFrame

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [CommRing K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace UniformFrame

variable (B : UniformFrame K G s t d o)

variable [GradedAlgebra G]

open PencilLift
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

include hs ht in
theorem ratio_basic :
    (Proj G).basicOpen (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) =
      Proj.basicOpen G t ⊓ Proj.basicOpen G s := by
  let U := Proj.basicOpen G t
  let a := Away.mk G ht 1 s (by simpa using hs)
  let x := Proj.awayToSection G t a
  let e := Proj.basicOpenIsoSpec G t ht Nat.one_pos
  have he : Away.isLocalizationElem ht hs = a := by
    simp [Away.isLocalizationElem, a]
  have h1 := Proj.awayι_preimage_basicOpen (𝒜 := G) ht Nat.one_pos hs Nat.one_pos
  rw [he] at h1
  have h : U.ι ⁻¹ᵁ (Proj G).basicOpen x = U.ι ⁻¹ᵁ Proj.basicOpen G s := by
    calc
      _ = U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen x :=
          (Scheme.Opens.toSpecΓ_preimage_basicOpen U x).symm
      _ = e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
        rw [show e.hom = U.toSpecΓ ≫ Spec.map (Proj.awayToSection G t) from rfl,
          Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
      _ = _ := by
        rw [← h1, ← Proj.basicOpenIsoSpec_inv_ι, ← Scheme.Hom.comp_preimage]
        change (e.hom ≫ e.inv ≫ U.ι) ⁻¹ᵁ _ = _
        rw [Iso.hom_inv_id_assoc]
  have hh := congrArg (fun W => U.ι ''ᵁ W) h
  rw [U.ι.image_preimage_eq_opensRange_inf, U.ι.image_preimage_eq_opensRange_inf,
    U.opensRange_ι, inf_eq_right.mpr ((Proj G).basicOpen_le x)] at hh
  exact hh

end UniformFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [CommRing K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace UniformFrame

variable (B : UniformFrame K G s t d o)

variable [GradedAlgebra G]

open PencilLift
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

theorem ratio_cross (n : ℕ) (v : A) (hv : v ∈ G n) :
    awayMap G hs (rfl : t * s = t * s) (Away.mk G ht n v (by simpa using hv)) =
      awayMap G hs (rfl : t * s = t * s) (Away.mk G ht 1 s (by simpa using hs)) ^ n *
      awayMap G ht (mul_comm t s) (Away.mk G hs n v (by simpa using hv)) := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul, val_pow, awayMap_mk, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    pow_one, mul_pow]
  ring

theorem ratio_inv :
    awayMap G hs (rfl : t * s = t * s) (Away.mk G ht 1 s (by simpa using hs)) *
      awayMap G ht (mul_comm t s) (Away.mk G hs 1 t (by simpa using ht)) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul, val_one, awayMap_mk, Away.val_mk, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ac_rfl

variable {w : A} {W : (Proj G).Opens}

theorem section_res (h : w = t * s) (e : W = Proj.basicOpen G w)
    (l : W ≤ Proj.basicOpen G t) (z : Away G t) :
    (Proj G).presheaf.map (homOfLE l).op (Proj.awayToSection G t z) =
      (Proj G).presheaf.map (eqToHom e).op (Proj.awayToSection G w (awayMap G hs h z)) := by
  subst W
  have ha := congrArg (fun f : CommRingCat.of (Away G t) ⟶ Γ(Proj G, Proj.basicOpen G w) => f z)
    (Proj.awayMap_awayToSection G hs h)
  simp only [eqToHom_refl, op_id]
  exact ha.symm

end UniformFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [CommRing K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace UniformFrame

variable (B : UniformFrame K G s t d o)

variable [GradedAlgebra G]

open PencilLift WP.AlgebraicGeometry.CurveGenus
variable (hs : s ∈ G 1) (ht : t ∈ G 1)

theorem gluing_inv :
    left (Proj.basicOpen G t) (Proj.basicOpen G s)
        (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) *
      right (Proj.basicOpen G t) (Proj.basicOpen G s)
        (Proj.awayToSection G s (Away.mk G hs 1 t (by simpa using ht))) = 1 := by
  let e := (Proj.basicOpen_mul G t s).symm
  let L := section_res hs (rfl : t * s = t * s) e inf_le_left
  let R := section_res ht (mul_comm t s) e inf_le_right
  exact (congrArg₂ (· * ·) (L _) (R _)).trans (by
    rw [← map_mul, ← map_mul, ratio_inv, map_one, map_one])

theorem gluing_matches (n : ℕ) (v : A) (hv : v ∈ G n) :
    Matches (Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))) n
      (Proj.awayToSection G t (Away.mk G ht n v (by simpa using hv)))
      (Proj.awayToSection G s (Away.mk G hs n v (by simpa using hv))) := by
  let e := (Proj.basicOpen_mul G t s).symm
  let L := section_res hs (rfl : t * s = t * s) e inf_le_left
  let R := section_res ht (mul_comm t s) e inf_le_right
  refine (L (Away.mk G ht n v (by simpa using hv))).trans ?_
  rw [ratio_cross hs ht n v hv, map_mul, map_pow, map_mul, map_pow, ← L, ← R]

variable [Finite ι]

def coordinates (B : UniformFrame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1) :
    Coordinates (Proj G) where
  U := Proj.basicOpen G t
  V := Proj.basicOpen G s
  g := Proj.awayToSection G t (Away.mk G ht 1 s (by simpa using hs))
  f := Proj.awayToSection G s (Away.mk G hs 1 t (by simpa using ht))
  affineU := Proj.isAffineOpen_basicOpen G t ht Nat.one_pos
  affineV := Proj.isAffineOpen_basicOpen G s hs Nat.one_pos
  cover := B.cover
  basicU := ratio_basic hs ht
  basicV := ratio_basic ht hs
  reciprocal := gluing_inv hs ht

omit [Finite ι] in
theorem unit_dehom :
    Proj.awayToSection G t (Away.mk G ht (d o) (B.v o) (by simpa using B.mem o)) = 1 := by
  have h : Away.mk G ht (d o) (B.v o) (by simpa using B.mem o) = 1 := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_one, B.degree_zero, B.unit, pow_zero]
    exact Localization.mk_one
  rw [h, map_one]

def onProj (B : UniformFrame K G s t d o) (hs : s ∈ G 1) (ht : t ∈ G 1) :
    AffineFrame (gradedProjToCoefficients G) (B.coordinates hs ht) d o where
  x i := Proj.awayToSection G t (Away.mk G ht (d i) (B.v i) (by simpa using B.mem i))
  y i := Proj.awayToSection G s (Away.mk G hs (d i) (B.v i) (by simpa using B.mem i))
  unitU := B.unit_dehom ht
  unitV := B.swap.unit_dehom hs
  match_on i := gluing_matches hs ht (d i) (B.v i) (B.mem i)
  basisU := B.chart_basis hs ht
  basisV := B.swap.chart_basis ht hs

end UniformFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table PencilLift

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (a : Coord (weight m r) none →ₐ[ℂ] R)

attribute [local instance] standardGrading

def standardCoordinates : Coordinates (curve a) :=
  (standardUniform a).swap.coordinates (variableAt_mem a true) (variableAt_mem a false)

def standardAffineFrame : AffineFrame (ground a) (standardCoordinates a) (weight m r) none :=
  (standardUniform a).swap.onProj (variableAt_mem a true) (variableAt_mem a false)

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
