import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveEtale

/-! The two maps out of the self-comparison agree on the entire projective curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis



open SmoothParameterChanges

variable {Y₀ : Over (pullback axis axis)}
    (d : (actualStableChartComparison axis axis model model).obj.RepresentableBy Y₀)
local notation "l" => Y₀.hom ≫ pullback.fst axis axis
local notation "r" => Y₀.hom ≫ pullback.snd axis axis


include d in
private theorem same_on_patch {Z : Scheme.{0}} (u : Z ⟶ Y₀.left)
    (a b : Z ⟶ Patch ℂ) (ha : a ≫ inclusion = u ≫ l) (hb : b ≫ inclusion = u ≫ r) :
    u ≫ l = u ≫ r := by
  let y := u ≫ l
  obtain ⟨v,hv,hv'⟩ := compare_lift d y y rfl (𝟙 _)
  obtain ⟨h,⟨f⟩⟩ := (on_patch d 0 y a).mp ⟨v,hv,hv'.trans ha.symm⟩
  obtain ⟨k,⟨g⟩⟩ := (on_patch d 0 y b).mp ⟨u,rfl,hb.symm⟩
  obtain ⟨W,e,t,_⟩ := conicAtlas axis model
  let c := (e (labelPermutation 0)).some
  obtain ⟨s,hs,hs'⟩ := compare_lift c _ _ h f
  obtain ⟨w,hw,hw'⟩ := compare_lift c _ _ k g
  have := (t (labelPermutation 0)).2.2.2.1
  have he : s = w := (cancel_mono _).mp (hs.trans hw.symm)
  subst w
  rw [← ha, ← hb, ← hs', ← hw']

include d in
theorem self_comparison_eq : (l) = (r) := by
  obtain ⟨hl,hr⟩ := projection_pair d
  let _ : IsIntegral (projectiveLine ℂ) := ProjectiveLineGeometry.projectiveLine_integral ℂ
  let _ : IsProper axis := ProjectiveLineRigidity.lineStructure_proper ℂ
  let _ := LocallyOfFiniteType.isLocallyNoetherian axis
  let _ := WP.AlgebraicGeometry.actualEtale_isReduced (l)
  let V := (inclusion).opensRange
  let U := (l) ⁻¹ᵁ V ⊓ (r) ⁻¹ᵁ V
  have hV : Dense (V : Set (projectiveLine ℂ)) := by
    apply V.isOpen.dense
    let z := GlobalBoundary.localZero ℂ ℂ (RingHom.id ℂ) (IsLocalRing.closedPoint ℂ)
    exact ⟨inclusion z,z,rfl⟩
  have : IsDominant U.ι := by
    rw [isDominant_iff, DenseRange, U.range_ι]
    exact (hV.preimage (l).isOpenMap).inter_of_isOpen_left (hV.preimage (r).isOpenMap)
      (V.isOpen.preimage (l).continuous)
  refine ext_of_isDominant_of_isSeparated axis (by rw [Category.assoc, pullback.condition,
    Category.assoc]) U.ι ?_
  have h₁ : Set.range ⇑(U.ι ≫ l) ⊆ Set.range ⇑(inclusion) := by
    rintro _ ⟨x,rfl⟩
    exact x.property.1
  have h₂ : Set.range ⇑(U.ι ≫ r) ⊆ Set.range ⇑(inclusion) := by
    rintro _ ⟨x,rfl⟩
    exact x.property.2
  exact same_on_patch d U.ι _ _ (IsOpenImmersion.lift_fac _ _ h₁)
    (IsOpenImmersion.lift_fac _ _ h₂)

end WP.AlgebraicGeometry.MarkedCurves.FourChart
