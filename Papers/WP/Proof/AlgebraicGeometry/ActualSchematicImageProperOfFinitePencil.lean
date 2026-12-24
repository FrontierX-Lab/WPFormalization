import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageProperOfRatioCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualProperMonoFiniteLineChart

/-! A principal cover of the original curve by finite pencils controls the
global kernel image. The pencils need not agree on any overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] {X Y P : Scheme.{0}}

private theorem chart_map_sections (W : X.Opens) {A : CommRingCat.{0}}
    (r : A ⟶ Γ(X, W)) :
    affineGroundConstants (W.toSpecΓ ≫ Spec.map r) ⊤ ≫ W.topIso.hom = r := by
  let g := W.toSpecΓ ≫ Spec.map r
  have hg : affineGroundConstants g ⊤ = (Scheme.ΓSpecIso A).inv ≫ g.appTop :=
    congrArg ((Scheme.ΓSpecIso A).inv ≫ ·) g.appLE_eq_app
  change affineGroundConstants g ⊤ ≫ W.topIso.hom = r
  rw [hg]
  unfold g
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
  simp

private abbrev loc (r : R) := Spec.algebraMap R (Localization.Away r)

/-- A pencil after just one localization gives finite sections for every
affine target chart supported over that principal open. -/
theorem actualPrincipalPencil_chartSections_finite
    (q : X ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (p : P ⟶ Spec (CommRingCat.of R)) (k : X ⟶ P) [IsProper k] (hk : k ≫ p = q)
    (r : R) (ρ : Polynomial K →+* Localization.Away r)
    (e : pullback q (loc r) ⟶ Line K (Localization.Away r) ρ) [IsFinite e]
    (he : e ≫ toBase K (Localization.Away r) ρ = pullback.snd q (loc r))
    (U : P.affineOpens) [IsNoetherianRing Γ(P, U.val)]
    (hU : U.val ≤ p ⁻¹ᵁ (loc r).opensRange) :
    (k.app U.val).hom.Finite := by
  have hAff : IsAffineOpen U.val := U.property
  let W := k ⁻¹ᵁ U.val
  let g := W.toSpecΓ ≫ Spec.map (k.app U.val)
  have hg : g = (k ∣_ U.val) ≫ hAff.isoSpec.hom :=
    Scheme.Opens.toSpecΓ_naturality k U.val
  let _ : IsProper g := by rw [hg]; infer_instance
  have hrange : Set.range (hAff.fromSpec ≫ p) ⊆ Set.range (loc r) := by
    rintro _ ⟨x, rfl⟩
    have hx : hAff.fromSpec x ∈ U.val := by
      exact (Set.range_subset_iff.mp hAff.range_fromSpec.le) x
    exact hU hx
  let v := IsOpenImmersion.lift (loc r) (hAff.fromSpec ≫ p) hrange
  have hv : v ≫ loc r = hAff.fromSpec ≫ p := IsOpenImmersion.lift_fac _ _ _
  have hw : W.ι ≫ q = (g ≫ v) ≫ loc r := by
    rw [Category.assoc, hv, hg, Category.assoc, hAff.isoSpec_hom_fromSpec_assoc,
      ← Category.assoc, morphismRestrict_ι, Category.assoc, hk]
  let j : W.toScheme ⟶ pullback q (loc r) := pullback.lift W.ι (g ≫ v) hw
  let _ : Mono j := mono_of_mono_fac (show j ≫ pullback.fst q (loc r) = W.ι from
    pullback.lift_fst _ _ _)
  have hj : j ≫ pullback.snd q (loc r) = g ≫ Spec.map (Spec.preimage v) := by
    rw [Spec.map_preimage]
    exact pullback.lift_snd _ _ _
  have hf := actualProperMonoChart_globalFunctions_finite ρ (Spec.preimage v).hom
    (pullback.snd q (loc r)) e he j g hj
  have htop : (affineGroundConstants g ⊤ ≫ W.topIso.hom).hom.Finite := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Finite.of_surjective W.topIso.hom.hom
      W.topIso.commRingCatIsoToRingEquiv.surjective).comp hf
  unfold g at htop
  rw [chart_map_sections] at htop
  exact htop

/-- The image of a proper source admitting local finite pencils is proper
if its ambient scheme maps affinely to a separated scheme locally of finite type.
The ambient scheme itself need not be locally of finite type. -/
theorem actualSchematicImage_proper_of_principalPencils [IsNoetherianRing R]
    (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]
    (f : X ⟶ Y) [QuasiCompact f] (b : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated b] (hf : f ≫ b = q)
    (p : P ⟶ Spec (CommRingCat.of R)) [IsSeparated p] [LocallyOfFiniteType p]
    (a : Y ⟶ P) [IsAffineHom a] (ha : a ≫ p = b)
    (hpencil : ∀ z : Spec (CommRingCat.of R), ∃ r : R, r ∉ z.asIdeal ∧
      ∃ (ρ : Polynomial K →+* Localization.Away r)
        (e : pullback q (loc r) ⟶ Line K (Localization.Away r) ρ),
        IsFinite e ∧ e ≫ toBase K (Localization.Away r) ρ = pullback.snd q (loc r)) :
    IsProper (f.imageι ≫ b) := by
  let _ : IsProper (f ≫ b) := hf.symm ▸ (inferInstance : IsProper q)
  let _ : IsProper f := IsProper.of_comp f b
  let _ : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let k := f ≫ a
  have hk : k ≫ p = q := by
    unfold k
    rw [Category.assoc, ha, hf]
  let _ : IsProper (k ≫ p) := hk.symm ▸ (inferInstance : IsProper q)
  let _ : IsProper k := IsProper.of_comp k p
  have cover (x : X) : ∃ U : P.affineOpens, k x ∈ U.val ∧ (k.app U.val).hom.Finite := by
    obtain ⟨r, hr, ρ, e, he, hproj⟩ := hpencil (p (k x))
    have hx : k x ∈ p ⁻¹ᵁ (loc r).opensRange := by
      have hrange : (loc r).opensRange = PrimeSpectrum.basicOpen r :=
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) r
      rw [hrange]
      exact hr
    obtain ⟨V, hV, hv, hs⟩ := exists_isAffineOpen_mem_and_subset hx
    let U : P.affineOpens := ⟨V, hV⟩
    let _ : IsNoetherianRing Γ(P, U.val) := IsLocallyNoetherian.component_noetherian U
    let _ : IsFinite e := he
    exact ⟨U, hv, actualPrincipalPencil_chartSections_finite q p k hk r ρ e hproj U hs⟩
  choose U hx hfin using cover
  let V : X → Y.affineOpens := fun x => ⟨_, (U x).property.preimage a⟩
  let A (x : X) : CommRingCat := Γ(P, (U x).val)
  let _ : ∀ x, IsNoetherianRing (A x) :=
    fun x => IsLocallyNoetherian.component_noetherian (U x)
  refine actualSchematicImage_proper_of_ratioCharts f b V (fun x => ⟨x, hx x⟩) A
    (fun x => p.appLE ⊤ (U x).val le_top) (fun x => a.app (U x).val)
    (fun x => p.finiteType_appLE (isAffineOpen_top _) (U x).property le_top) ?_ hfin
  intro x
  rw [a.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, ha]

end WP.AlgebraicGeometry.MarkedCurves
