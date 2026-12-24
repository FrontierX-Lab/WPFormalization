import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedFamilyFibres

/-! Smooth marked points carried by the residual side avoid the attached tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)



variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g : ℕ}
    [IsReduced Z] [ConnectedSpace ↥Z]
    [IrreducibleSpace ↥Y] {q : Y ⟶ pt K} {r : Z ⟶ pt K}
    {a : pt K ⟶ X} {b : pt K ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem avoids (hj : j ≫ r = q)
    (h : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (hy : PrestableFieldFibre q 1) (hz : PrestableFieldFibre r (g + 1)) (hg : 0 < g) :
    ∀ x : Z, SmoothAt r x → x ∈ Set.range i → x ∉ Set.range j := by
  let _ : IsProper r := hz.proper
  let _ : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  let _ : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace r
  let _ : IsNoetherian Z := ⟨⟩
  have hn : ¬ Surjective j := by
    intro hu
    let _ : IsIso j := isIso_of_isClosedImmersion_of_surjective j
    have e := (prestableFieldFibre_of_iso hz (asIso j) hj).genus.symm.trans hy.genus
    omega
  let _ : Nontrivial ↥Y := by
    rcases subsingleton_or_nontrivial ↥Y with he|he
    · have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
      rw [hy.dimension] at h₀
      norm_num at h₀
    exact he
  obtain ⟨hT,hI⟩ := complement h hc hn
  intro x hs hx hx'
  let _ : IsDomain (Z.presheaf.stalk x) := actualSmoothAt_stalk_isDomain r x hs
  obtain ⟨B,hB,hne,hxB⟩ := (show x ∈ otherComponentSet (Set.range j) from hI ▸ hx)
  exact hne (actual_uniqueComponent_of_integralStalk x B (Set.range j) hB hT hxB hx')



open SepTree.Cutting

variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]

include s in
theorem avoids_tail (hg : 0 < g)
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (t : Fin n) (hm : Set.range (D.prestable.marks t) ⊆ Set.range i) :
    Disjoint (Set.range (D.prestable.marks t)) (Set.range j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ hx
  let K := IsLocalRing.ResidueField (S.presheaf.stalk x)
  let y : pt K ⟶ S := S.fromSpecResidueField x
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsIntegral (pullback E.prestable.projection y) :=
    actualStableOnePointField_isIntegral_overField (cartesianStableFamily E y)
  let _ : IsReduced (pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced D.prestable y
  let _ : ConnectedSpace ↥(pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace D.prestable y
  obtain ⟨_,_,hs,hs'⟩ := cover ha (E.prestable.section_eq 0) hi hj h hc y
  let d := D.prestable
  let o := IsLocalRing.closedPoint K
  let z := fibreMarks d y t o
  have he : pullback.fst d.projection y z = d.marks t x := by
    change (fibreMarks d y t ≫ pullback.fst d.projection y) o = _
    rw [first_projection, Scheme.Hom.comp_apply]
    exact congrArg (d.marks t) (Scheme.fromSpecResidueField_apply x o)
  have hsm : SmoothAt (pullback.snd d.projection y) z :=
    actualStableMark_smoothAt_overField (cartesianStableFamily D y) t o
  exact avoids (fibreMap_snd y j hj) hs hs' (E.prestable.geometricFibres K y)
    (d.geometricFibres K y) hg z hsm (fibreMap_mem_range y i hi z
      (he.symm ▸ hm (Set.mem_range_self x))) (fibreMap_mem_range y j hj z (he.symm ▸ hx))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
