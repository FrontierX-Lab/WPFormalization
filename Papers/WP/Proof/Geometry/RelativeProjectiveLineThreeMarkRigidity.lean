import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements
import Papers.WP.Proof.Geometry.Node.ProjectiveLineTwoChartRingRigidity

/-! An automorphism of the actual relative projective line that fixes the
three standard sections is the identity, including on nonreduced bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial LaurentPolynomial
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

private theorem fixed_chart_range (e : Line K R ρ ≅ Line K R ρ) (b : Bool)
    (hMark : chartMark K R ρ (!b) 0 ≫ e.hom = chartMark K R ρ (!b) 0) :
    Set.range (polynomialChart K R ρ b ≫ e.hom) =
      Set.range (polynomialChart K R ρ b) := by
  let mark := chartMark K R ρ (!b) 0
  have hMarkPoint (x : Spec (CommRingCat.of R)) : e.hom (mark x) = mark x :=
    congrArg (fun f : Spec (CommRingCat.of R) ⟶ Line K R ρ => f x) hMark
  have hPre : e.hom ⁻¹' Set.range mark = Set.range mark := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,e.hom.homeomorph.injective ((hMarkPoint x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,(hMarkPoint x).symm⟩
  have hc := congrArg (fun s : Set (Line K R ρ) => sᶜ) hPre
  have hComplement : Set.range mark =
      (Set.range (polynomialChart K R ρ b))ᶜ := by
    dsimp only [mark]
    rw [zero_chartMark_range, Bool.not_not, Scheme.Hom.coe_opensRange]
  rw [hComplement, Set.preimage_compl, compl_compl, compl_compl] at hc
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : polynomialChart K R ρ b x ∈
        e.hom ⁻¹' Set.range (polynomialChart K R ρ b) := by
      rw [hc]
      exact ⟨x,rfl⟩
    exact hx
  · intro y hy
    obtain ⟨z,rfl⟩ := e.hom.homeomorph.surjective y
    have hz : z ∈ Set.range (polynomialChart K R ρ b) := by
      rw [← hc]
      exact hy
    obtain ⟨x,rfl⟩ := hz
    exact ⟨x,rfl⟩

private def chartRestriction (e : Line K R ρ ≅ Line K R ρ) (b : Bool)
    (hMark : chartMark K R ρ (!b) 0 ≫ e.hom = chartMark K R ρ (!b) 0) :
    Spec (CommRingCat.of (Polynomial R)) ≅ Spec (CommRingCat.of (Polynomial R)) :=
  IsOpenImmersion.isoOfRangeEq (polynomialChart K R ρ b ≫ e.hom)
    (polynomialChart K R ρ b) (fixed_chart_range K R ρ e b hMark)

@[reassoc]
private theorem chartRestriction_chart (e : Line K R ρ ≅ Line K R ρ) (b : Bool) (hMark) :
    (chartRestriction K R ρ e b hMark).hom ≫ polynomialChart K R ρ b =
      polynomialChart K R ρ b ≫ e.hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private def polynomialSpectrumAlgEquiv
    (a : Spec (CommRingCat.of (Polynomial R)) ≅ Spec (CommRingCat.of (Polynomial R)))
    (hR : a.hom ≫ Spec.map (CommRingCat.ofHom (C : R →+* R[X])) =
      Spec.map (CommRingCat.ofHom (C : R →+* R[X]))) :
    R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofRingEquiv (f :=
    { (Spec.preimage a.hom).hom with
      invFun := (Spec.preimage a.inv).hom
      left_inv := by
        intro p
        have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial R)) ⟶
          Spec (CommRingCat.of (Polynomial R)) => (Spec.preimage f).hom p) a.inv_hom_id
        rw [Spec.preimage_comp, Spec.preimage_id] at h
        exact h
      right_inv := by
        intro p
        have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial R)) ⟶
          Spec (CommRingCat.of (Polynomial R)) => (Spec.preimage f).hom p) a.hom_inv_id
        rw [Spec.preimage_comp, Spec.preimage_id] at h
        exact h }) (by
    intro r
    have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial R)) ⟶
      Spec (CommRingCat.of R) => (Spec.preimage f).hom r) hR
    rw [Spec.preimage_comp, Spec.preimage_map] at h
    exact h)

private theorem polynomialSpectrumAlgEquiv_spec
    (a : Spec (CommRingCat.of (Polynomial R)) ≅ Spec (CommRingCat.of (Polynomial R))) (hR) :
    Spec.map (CommRingCat.ofHom (polynomialSpectrumAlgEquiv R a hR).toRingHom) = a.hom :=
  Spec.map_preimage a.hom

private theorem chartRestriction_ground (e : Line K R ρ ≅ Line K R ρ) (b : Bool) (hMark)
    (hR : e.hom ≫ toBase K R ρ = toBase K R ρ) :
    (chartRestriction K R ρ e b hMark).hom ≫
        Spec.map (CommRingCat.ofHom (C : R →+* R[X])) =
      Spec.map (CommRingCat.ofHom (C : R →+* R[X])) := by
  change (chartRestriction K R ρ e b hMark).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) = _
  rw [← polynomialChart_ground K R ρ b, chartRestriction_chart_assoc, hR]
  exact polynomialChart_ground K R ρ b

private def chartRestrictionAlg (e : Line K R ρ ≅ Line K R ρ) (b : Bool)
    (hMark : chartMark K R ρ (!b) 0 ≫ e.hom = chartMark K R ρ (!b) 0)
    (hR : e.hom ≫ toBase K R ρ = toBase K R ρ) : R[X] ≃ₐ[R] R[X] :=
  polynomialSpectrumAlgEquiv R (chartRestriction K R ρ e b hMark)
    (chartRestriction_ground K R ρ e b hMark hR)

private theorem chartRestrictionAlg_eval (e : Line K R ρ ≅ Line K R ρ) (b : Bool)
    (hMark) (hR : e.hom ≫ toBase K R ρ = toBase K R ρ)
    (r : R) (hr : chartMark K R ρ b r ≫ e.hom = chartMark K R ρ b r) :
    (chartRestrictionAlg K R ρ e b hMark hR X).eval r = r := by
  have hs : Spec.map (CommRingCat.ofHom (evalRingHom r)) ≫
      (chartRestriction K R ρ e b hMark).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom r)) := by
    apply (cancel_mono (polynomialChart K R ρ b)).mp
    rw [Category.assoc, chartRestriction_chart, ← Category.assoc]
    exact hr
  have hspec : Spec.map (CommRingCat.ofHom (chartRestrictionAlg K R ρ e b hMark hR).toRingHom) =
      (chartRestriction K R ρ e b hMark).hom := polynomialSpectrumAlgEquiv_spec R _ _
  rw [← hspec, ← Spec.map_comp] at hs
  have hx := congrArg (fun f : CommRingCat.of (Polynomial R) ⟶ CommRingCat.of R => f.hom X)
    (Spec.map_injective hs)
  change (chartRestrictionAlg K R ρ e b hMark hR X).eval r = X.eval r at hx
  simpa only [Polynomial.eval_X] using hx

private theorem chartRestriction_overlap (e : Line K R ρ ≅ Line K R ρ)
    (h0 : chartMark K R ρ false 0 ≫ e.hom = chartMark K R ρ false 0)
    (hInfty : chartMark K R ρ true 0 ≫ e.hom = chartMark K R ρ true 0)
    (hR : e.hom ≫ toBase K R ρ = toBase K R ρ) :
    (chartRestrictionAlg K R ρ e true h0 hR X).toLaurent *
      LaurentPolynomial.invert ((chartRestrictionAlg K R ρ e false hInfty hR X).toLaurent) = 1 := by
  let a := chartRestriction K R ρ e true h0
  let b := chartRestriction K R ρ e false hInfty
  let f := overlapMorphism R true ≫ a.hom
  let g := overlapMorphism R false ≫ b.hom
  have hfg : f ≫ polynomialChart K R ρ true = g ≫ polynomialChart K R ρ false := by
    dsimp only [f,g]
    simp only [Category.assoc]
    have ha := chartRestriction_chart K R ρ e true h0
    have hb := chartRestriction_chart K R ρ e false hInfty
    change a.hom ≫ polynomialChart K R ρ true = _ at ha
    change b.hom ≫ polynomialChart K R ρ false = _ at hb
    rw [ha,hb]
    simpa only [Category.assoc] using congrArg (fun k => k ≫ e.hom) (overlap_square K R ρ).symm
  let ov := overlap_isPullback K R ρ
  let j := ov.lift f g hfg
  have hjA : j ≫ overlapMorphism R true = f := ov.lift_fst _ _ _
  have hjB : j ≫ overlapMorphism R false = g := ov.lift_snd _ _ _
  have ha := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
      Spec (CommRingCat.of (Polynomial R)) => (Spec.preimage f).hom X) hjA
  have hb := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶
      Spec (CommRingCat.of (Polynomial R)) => (Spec.preimage f).hom X) hjB
  simp only [f,g,Spec.preimage_comp,overlapMorphism,Spec.preimage_map] at ha hb
  change (Spec.preimage j).hom (overlapRingMap R true X) =
    overlapRingMap R true (chartRestrictionAlg K R ρ e true h0 hR X) at ha
  change (Spec.preimage j).hom (overlapRingMap R false X) =
    overlapRingMap R false (chartRestrictionAlg K R ρ e false hInfty hR X) at hb
  rw [positive_overlap, toLaurent_X] at ha
  rw [negative_overlap, RingHom.comp_apply, RingHom.comp_apply, positive_overlap,
    toLaurent_X] at hb
  change (Spec.preimage j).hom (invert (T 1)) =
    invert ((chartRestrictionAlg K R ρ e false hInfty hR X).toLaurent) at hb
  rw [invert_T] at hb
  have h := congrArg (Spec.preimage j).hom
    (show (T (1 : ℤ) : LaurentPolynomial R) * T (-1) = 1 by rw [← T_add]; simp)
  rwa [map_mul, map_one, ha, hb] at h

/-- Full three-section rigidity of the genuine relative scheme over a
possibly nonreduced coefficient ring. -/
theorem three_chart_marks_rigid (e : Line K R ρ ≅ Line K R ρ)
    (hR : e.hom ≫ toBase K R ρ = toBase K R ρ)
    (h0 : chartMark K R ρ false 0 ≫ e.hom = chartMark K R ρ false 0)
    (h1 : chartMark K R ρ true 1 ≫ e.hom = chartMark K R ρ true 1)
    (hInfty : chartMark K R ρ true 0 ≫ e.hom = chartMark K R ρ true 0) :
    e = Iso.refl _ := by
  obtain ⟨ht,hf⟩ := LaurentMatching.polynomial_charts_rigid_over_ring
    (chartRestrictionAlg K R ρ e true h0 hR) (chartRestrictionAlg K R ρ e false hInfty hR)
    (chartRestrictionAlg_eval K R ρ e true h0 hR 0 hInfty)
    (chartRestrictionAlg_eval K R ρ e false hInfty hR 0 h0)
    (chartRestrictionAlg_eval K R ρ e true h0 hR 1 h1)
    (chartRestriction_overlap K R ρ e h0 hInfty hR)
  have he (b : Bool) (hMark) : chartRestrictionAlg K R ρ e b hMark hR = AlgEquiv.refl := by
    cases b
    · exact hf
    · exact ht
  apply Iso.ext
  apply (twoChartCover K R ρ).hom_ext
  intro b
  change polynomialChart K R ρ b ≫ e.hom = polynomialChart K R ρ b ≫ 𝟙 _
  have hMark : chartMark K R ρ (!b) 0 ≫ e.hom = chartMark K R ρ (!b) 0 := by
    cases b
    · exact hInfty
    · exact h0
  have hLift : (chartRestriction K R ρ e b hMark).hom = 𝟙 _ := by
    have h := polynomialSpectrumAlgEquiv_spec R (chartRestriction K R ρ e b hMark)
      (chartRestriction_ground K R ρ e b hMark hR)
    change Spec.map (CommRingCat.ofHom (chartRestrictionAlg K R ρ e b hMark hR).toRingHom) =
      (chartRestriction K R ρ e b hMark).hom at h
    rw [he b hMark] at h
    exact h.symm.trans (Spec.map_id _)
  rw [← chartRestriction_chart K R ρ e b hMark, hLift, Category.id_comp, Category.comp_id]

end WP.Geometry.RelativeP1
