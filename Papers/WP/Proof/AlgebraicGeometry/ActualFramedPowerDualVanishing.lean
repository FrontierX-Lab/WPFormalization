import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerFunctional

/-! Tensor powers with nonempty proper nonvanishing open detect positivity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PositiveTest

open ValuedPower WP.Geometry.GroundSections WP.Geometry.ModuleHomSheaf.UnitPullback

variable {X : Scheme.{0}} {N : X.Modules} {ι : Type} (O : ι → X.Opens) (I : Atlas N O)

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

variable (φ : N ⟶ unit X)

private theorem res_ne {U : X.Opens} {a : Γ(X, U)} (h : a ≠ 0) :
    res (inf_le_right : (⊤ : X.Opens) ⊓ U ≤ U) a ≠ 0 := by
  suffices ∀ V : X.Opens, V = U → ∀ hV : V ≤ U, res hV a ≠ 0 from
    this _ (top_inf_eq U) _
  rintro V rfl hV
  have hId : (homOfLE hV).op = 𝟙 (op V) := Subsingleton.elim _ _
  change X.presheaf.map (homOfLE hV).op a ≠ 0
  rw [hId]
  exact ne_of_eq_of_ne (ConcreteCategory.congr_hom (X.presheaf.map_id _) a) h

variable [IsIntegral X] [IsNoetherian X]

set_option maxHeartbeats 850000 in
-- Detection uses the actual pullback and over-open module functors.
private theorem coeff_ne (hO : iSup O = ⊤) (hφ : φ ≠ 0)
    (i : ι) (x : X) (hx : x ∈ O i) : dualCoeff O I φ i ≠ 0 := by
  let W := O i
  let : NoetherianSpace ↥W.toScheme := W.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let : QuasiCompact W.ι := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hDense : Dense (W : Set X) := W.isOpen.dense ⟨x, hx⟩
  let b : (unit X).over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W) := Iso.refl _
  intro hz
  exact hφ (actualSingleFrameMorphism_eq_zero_of_coefficient_zero W hDense (I i)
    b O hO (fun j => (actualOpenFrame_pullbackIso (I j)).symm)
      (fun j => (unitPullbackIso (O j).ι).symm) φ hz)

set_option maxHeartbeats 900000 in
-- A nonzero contraction on one integral open is a global unit.
/-- On an integral curve with constant global functions a power section
vanishing somewhere but not everywhere excludes every nonzero linear form. -/
theorem dual_vanish {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))
    (hConst : Function.Surjective (constants q)) (hO : iSup O = ⊤) {d : ℕ}
    (z : actualZariskiLinePowerSections O (frameCoeff O I) d)
    (x : X) (hx : x ∈ actualZariskiLinePowerSections_nonvanishing O (frameCoeff O I) z)
    (hproper : actualZariskiLinePowerSections_nonvanishing O (frameCoeff O I) z ≠ ⊤) :
    Subsingleton (N ⟶ unit X) := by
  suffices ∀ η : N ⟶ unit X, η = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro η
  by_contra hη
  obtain ⟨a, ha⟩ := contract O I η hO z
  have ha₀ : a ≠ 0 := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    change x ∈ X.basicOpen (z.val i) at hi
    have hw := X.basicOpen_le (z.val i) hi
    let W : X.Opens := ⊤ ⊓ O i
    let : Nonempty W := ⟨⟨x, hw⟩⟩
    let : IsDomain Γ(X, W) := IsIntegral.component_integral W
    have hn : z.val i ≠ 0 := by
      intro he
      rw [he, X.basicOpen_zero] at hi
      exact hi
    intro hz
    have e := ha i
    rw [hz, map_zero] at e
    have ha' : (z.val i : Γ(X, (⊤ : X.Opens) ⊓ O i)) *
        (res inf_le_right (dualCoeff O I η i)) ^ d = 0 := e.symm
    exact (mul_ne_zero (M₀ := Γ(X, W)) hn
      (pow_ne_zero d (res_ne (coeff_ne O I η hO hη i x hw.2)))) ha'
  obtain ⟨k, hk⟩ := hConst a
  have hk₀ : k ≠ 0 := by
    rintro rfl
    exact ha₀ (hk.symm.trans (map_zero (constants q).hom))
  have hu : IsUnit a := hk ▸ (isUnit_iff_ne_zero.mpr hk₀).map (constants q).hom
  apply hproper
  apply top_unique
  nth_rw 1 [← hO]
  refine iSup_le fun i => le_trans ?_ (le_iSup _ i)
  have he := hu.map (res (inf_le_left : (⊤ : X.Opens) ⊓ O i ≤ ⊤))
  rw [ha i] at he
  change O i ≤ X.basicOpen (z.val i)
  rw [X.basicOpen_of_isUnit (isUnit_of_mul_isUnit_left he)]
  exact le_inf le_top le_rfl

end WP.AlgebraicGeometry.MarkedCurves.PositiveTest
